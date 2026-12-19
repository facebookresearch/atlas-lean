# Regular languages are Σ₂-definable with three variables in the logic of subwords

Over a suitably enlarged alphabet, membership in any regular language is definable in the basic logic of the subword ordering by a $\Sigma_2$ formula with at most three variables.

**Lemma (Karandikar and Schnoebelen).** For every regular language $L \subseteq A^*$ there are an alphabet $A' \supseteq A$ and a formula $\phi_L(x)$ of the basic [logic of the subword ordering](first-order-logic-of-the-subword-ordering.md) over $A'$, in $\Sigma_2 \cap \mathrm{FO}^3$, such that for every $u \in A'^*$, $u \in L$ if and only if $A'^* \models \phi_L(u)$.

## Depends on

- [First-order logic of the subword ordering](first-order-logic-of-the-subword-ordering.md)

## Proof depends on

None.

## Proof sketch

Take a nondeterministic automaton for $L$ with states $Q$ disjoint from $A$, and let $A' = A \cup Q$. A run $q_0 a_1 q_1 \cdots a_n q_n$ is a word over $A'$, and $\phi_L(x)$ says that some $y$ alternates between states and letters, starts with an initial and ends with an accepting state, projects onto $A$ as $x$, and that every $z$ with $x \sqsubseteq z \sqsubseteq y$ containing exactly two state letters contains a subword $q a q'$ with $(q, a, q')$ a transition or a subword $q a a' q'$; this forces consecutive states of $y$ to follow transitions.

## Sources

- P. Karandikar and P. Schnoebelen, "Decidability in the logic of subsequences and supersequences", in *35th IARCS Annual Conference on Foundations of Software Technology and Theoretical Computer Science (FSTTCS 2015)*, Leibniz International Proceedings in Informatics 45, Schloss Dagstuhl, 2015, pp. 84–97, doi:10.4230/LIPIcs.FSTTCS.2015.84; read as arXiv:1510.03994v1, <https://arxiv.org/abs/1510.03994v1>: Section 3 (the simple properties of Section 3.1, Lemma 3.3 and its proof).
