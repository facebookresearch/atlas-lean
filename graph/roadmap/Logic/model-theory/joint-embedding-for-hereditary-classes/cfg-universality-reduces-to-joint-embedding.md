# Universality of context-free grammars reduces to joint embedding for universal Horn sentences

From a context-free grammar one can compute universal Horn sentences, over unary and binary relation symbols, whose finite models have the joint embedding property exactly when the grammar generates every nonempty word.

A *context-free grammar* $G = (N, \Sigma, P, S)$ has nonterminals $N$, terminals $\Sigma$, productions $A \to w$ with $A \in N$ and $w \in (N \cup \Sigma)^+$, and start symbol $S$; its language $L(G) \subseteq \Sigma^+$ consists of the nonempty terminal words derivable from $S$, and $G$ is *universal* if $L(G) = \Sigma^+$. A *universal Horn sentence* is a universal sentence whose quantifier-free part is a conjunction of clauses with at most one positive literal, without equality atoms, and $[\![\Phi]\!]_{<\omega}$ is the class of finite models of $\Phi$.

**Lemma (Bodirsky, Rydval and Schrottenloher).** For every context-free grammar $G = (N, \Sigma, P, S)$ one can compute a finite relational signature, with unary symbols $I$, $T$ and a binary symbol $R_a$ for each $a \in N \cup \Sigma$, and universal Horn sentences $\Phi_1$, $\Phi_2$ over it such that $[\![\Phi_1 \wedge \Phi_2]\!]_{<\omega}$ has the [joint embedding property](joint-embedding-property.md) if and only if $G$ is universal.

## Depends on

- [Joint embedding property](joint-embedding-property.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

None.

## Proof sketch

Assume without loss of generality $(A \to A) \in P$ for every nonterminal $A$; this does not change $L(G)$. The signature has unary symbols $I$, $T$ and a binary symbol $R_a$ for each $a \in N \cup \Sigma$. The sentence $\Phi_1$ contains, for every production $A \to a_1 \cdots a_n$, the Horn clause $\bigwedge_{i \in [n]} R_{a_i}(x_i, x_{i+1}) \Rightarrow R_A(x_1, x_{n+1})$, and the Horn clause $I(x_1) \wedge T(x_2) \wedge R_S(x_1, x_2) \Rightarrow \bot$, so that finite models derive along paths the nonterminals generating the word read on the path; $[\![\Phi_1]\!]_{<\omega}$ is closed under disjoint unions. A second sentence $\Phi_2$, depending only on $\Sigma$, contains Horn clauses that witness failures of the JEP unless they are prevented. Then $[\![\Phi_1 \wedge \Phi_2]\!]_{<\omega}$ has the JEP iff $L(G) = \Sigma^+$.

## Sources

- M. Bodirsky, J. Rydval and A. Schrottenloher, "Universal Horn Sentences and the Joint Embedding Property", *Discrete Mathematics & Theoretical Computer Science* 23(2), 2022, paper 4, <https://doi.org/10.46298/dmtcs.7435>; numbers from arXiv:2104.11123v6, <https://arxiv.org/abs/2104.11123v6>: Section 2 (universal Horn sentences, context-free grammars) and the proof of Theorem 3 (the sentences $\Phi_1$, $\Phi_2$, the clauses (2) and (3), and Claim 1).
