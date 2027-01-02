# Letter-bounded language with distinct letters

A language $L$ over an alphabet $\alpha$ is
letter-bounded with distinct letters if $L \subseteq a_1^* a_2^* \cdots a_k^*$ for some $k \ge 0$
and some pairwise distinct letters $a_1, \dots, a_k$ of $\alpha$, where $a_1^* a_2^* \cdots a_k^*$
is the set of the words $a_1^{m_1} a_2^{m_2} \cdots a_k^{m_k}$ with $m_1, \dots, m_k \ge 0$, which
is $\{\varepsilon\}$ for $k = 0$. Kutrib and Malcher call such a language bounded.

Here $\varepsilon$ denotes the empty word. Each block may be empty (see [Letter Block Language](../letter-block-language.md)).

## Sources

- Martin Kutrib and Andreas Malcher, "Bounded Languages Meet Cellular Automata with Sparse Communication", DCFS 2009, EPTCS 3, pp. 163–172, doi:10.4204/EPTCS.3.15, read in [arXiv:0907.5128v1](https://arxiv.org/abs/0907.5128v1), Section 2, p. 164 (bounded languages). The empty product and the use of an arbitrary ambient alphabet are conventions of this definition.
