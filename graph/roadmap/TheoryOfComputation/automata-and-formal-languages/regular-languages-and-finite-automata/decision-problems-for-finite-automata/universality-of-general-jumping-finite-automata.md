# Universality of general jumping finite automata is undecidable

A general jumping finite automaton reads its input discontinuously, deleting at each step a factor from anywhere in the word; no algorithm decides whether such an automaton accepts every word.

A *general jumping finite automaton* (GJFA) $M=(Q,\Sigma,R,s,F)$ has finitely many states, a start state $s$, final states $F$ and finitely many rules $(r,v,q)$ with $v\in\Sigma^*$. In one step, in state $r$, the automaton applies a rule $(r,v,q)$ by deleting an occurrence of the factor $v$ from any position of the remaining input and moves to $q$; the choices of rule and occurrence are nondeterministic, and a word is accepted if some computation ends in a final state with the empty word. Equivalently, $w\in L(M)$ iff $w=\varepsilon$ and $s\in F$, or $w$ is obtained from $\varepsilon$ by inserting, anywhere, the labels $v_d,v_{d-1},\dots,v_1$ of an accepting path $v_1,\dots,v_d$ in reverse order.

**Theorem (Vorel).** Given a GJFA $M$ over $\Sigma$, it is undecidable whether $L(M)=\Sigma^*$ (Theorem 5 of arXiv:1511.08642v1).

This answers a question of Meduna and Zemek. The class of GJFA languages is incomparable with the regular and the context-free languages, is not closed under the Boolean operations, and is contained in both the context-sensitive languages and NP.

## Depends on

- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Universality of context-free grammars is undecidable](../../../undecidable-problems/undecidable-problems-for-context-free-grammars/exists-not-tm2-decidable-univ.md)
- [Decidability of word membership for context-free grammars, including the empty word](../../../decision-procedures/emptiness-of-context-free-grammars/tm2-decidable-mem-language.md)
- [Primitive recursive elimination of empty and unit productions from encoded grammars](../../../decision-procedures/computable-reduction-of-context-free-grammars/primrec-reduce.md)
- [The language of the reduced grammar: exactly the nonempty words of the original language](../../../decision-procedures/computable-reduction-of-context-free-grammars/language-reduce.md)
- [Greibach normal form](../../context-free-grammars-and-parsing/greibach-normal-form/is-greibach-normal-form.md)
- [The terminal head and nonterminal tail of a nonempty Greibach production](../../context-free-grammars-and-parsing/greibach-normal-form/exists-terminal-head-of-output-ne-nil.md)

## Expansion

- A computable conversion of an encoded context-free grammar that does not generate $\varepsilon$ into an equivalent grammar in Greibach normal form over the same terminal alphabet, with no empty productions.
- A computable construction of the five-state GJFA $M_G$ from a grammar $G$ in this form, with explicit deletion rules. Write $\Sigma_T$ and $\Sigma_N$ for the terminal and nonterminal alphabets and $b_1,\dots,b_m$ for the auxiliary letters. For $\Gamma=\Sigma_T\cup\Sigma_N\cup\{b_1,\dots,b_m\}$, the required equivalence is $L(M_G)=\Gamma^*$ if and only if $L(G)=\Sigma_T^+$, the set of all nonempty terminal words.

## Sources

- Vojtěch Vorel, "Two Results on Discontinuous Input Processing", in *Descriptional Complexity of Formal Systems (DCFS 2016)*, Lecture Notes in Computer Science 9777, 2016, pp. 205–216, doi:[10.1007/978-3-319-41114-9_16](https://doi.org/10.1007/978-3-319-41114-9_16); read in arXiv:1511.08642v1 ([arXiv](https://arxiv.org/abs/1511.08642v1)): the introduction, Section 2 (insertion and the characterization of GJFA languages) and Theorem 5 with its proof.
