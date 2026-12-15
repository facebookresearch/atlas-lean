# Ehrenfeucht–Zeiger lower bound for regular expressions

Converting finite automata to regular expressions can require exponentially longer expressions: the walks from vertex 1 to vertex n in the complete digraph with distinct edge labels form an n-state DFA language needing two to the n minus one letter occurrences.

**Theorem (Ehrenfeucht and Zeiger, 1976).** For $n \ge 1$ let $\Sigma_n = \{a_{ij} : 1 \le i, j \le n\}$, an alphabet of $n^2$ letters, and let $Z_n \subseteq \Sigma_n^{\ast}$ be the set of words $a_{i_0 i_1} a_{i_1 i_2} \cdots a_{i_{k-1} i_k}$ with $k \ge 0$, $i_0 = 1$ and $i_k = n$, the labels of walks from vertex $1$ to vertex $n$ in the complete digraph on $\{1, \dots, n\}$ with loops (for $n = 1$ the empty word is included). $Z_n$ is accepted by the deterministic automaton $A_n$ with states $\{1, \dots, n\}$, initial state $1$, final states $\{n\}$ and transitions $\delta(i, a_{ij}) = j$; it is *partial*: $\delta(i, a_{kj})$ is undefined for $k \ne i$. Every regular expression over $\Sigma_n$ built from $\emptyset$, $\varepsilon$, letters, union, concatenation and Kleene star that denotes $Z_n$ contains at least $2^{n-1}$ occurrences of letters. For complete automata, adding a rejecting sink state to $A_n$ gives a complete DFA with $n + 1$ states for $Z_n$; hence for every $n \ge 2$ there is a complete DFA with $n$ states (over $(n-1)^2$ letters) whose language needs at least $2^{n-2}$ letter occurrences in any regular expression.

## Expansion

The alphabetic width of an expression is its number of letter occurrences. Since all edge labels are distinct, a word of $Z_n$ determines its walk, and every factor of a word of $Z_n$ determines the vertices it passes through. Ehrenfeucht and Zeiger argue by induction on $n$, analysing an expression of minimal width for $Z_n$ (or for the walk languages between two given vertices of a complete digraph): words of $Z_n$ that use every vertex many times force a starred subexpression whose language contains walks returning to some vertex $v$, and from the parts of the expression one extracts expressions for walk languages of the complete digraph on the remaining vertices, between two different pairs of endpoints, that occupy disjoint sets of letter occurrences. This yields a width recurrence $w(n) \ge 2\,w(n-1)$ with $w(1) \ge 1$, hence $w(n) \ge 2^{n-1}$. The complete-automaton version follows because the sink state does not change the language, and relabelling $n - 1$ as $n$ gives the stated bound for $n$-state complete DFAs.

Key unstated prerequisites needed before this node is ready for formalization:

- Regular expressions, their languages, and alphabetic width (number of letter occurrences).
- The walk languages of the complete digraph with distinct edge labels and their unique-walk property.
- The Ehrenfeucht–Zeiger extraction lemma: an expression for the walks between two vertices of the complete digraph on $n$ vertices contains, in disjoint sets of letter occurrences, expressions for walk languages of a complete digraph on $n - 1$ vertices for two endpoint pairs.

## Depends on

- [Kleene's theorem](../kleene-s-theorem/is-regular-iff-exists-regex.md)

## Proof depends on

- [Kleene's theorem](../kleene-s-theorem/is-regular-iff-exists-regex.md)

## Sources

- A. Ehrenfeucht and P. Zeiger, "Complexity measures for regular expressions", *Journal of Computer and System Sciences* 12 (1976), 134–146, [https://doi.org/10.1016/S0022-0000(76)80034-7](https://doi.org/10.1016/S0022-0000(76)80034-7) (main theorem: the lower bound $2^{n-1}$ on the number of letter occurrences of regular expressions for the walk languages $Z_n$ of complete digraphs).
