# The acceptance concept for a one-counter language

Let $\Sigma$ be a finite alphabet and let $\mathcal A$ be a deterministic one-counter automaton over $\Sigma$. Such an automaton is a deterministic pushdown automaton with a permanent bottom marker and just one other stack symbol; it starts with only the bottom marker and accepts by final state after consuming the input. Write $L(\mathcal A)$ for its accepted language and $\Sigma^+$ for the nonempty words over $\Sigma$.

Set $B=\{\mathsf c,\mathsf i,\mathsf r\}$. Use distinct role names $(a,b)$ for $a\in\Sigma$ and $b\in B$, with the tags designating call, internal and return roles, respectively. Let $x$ be a fresh internal role, and let $M$ be a fresh concept name. Fix visibly pushdown languages $P$ and $Q$ on these roles. Require that their words all have the form $(a_1,b_1)x\cdots x(a_n,b_n)$ with $n\ge 1$, and that projecting such a word to $a_1\cdots a_n$ gives $L(\mathcal A)\cap\Sigma^+$ as the image of $P$ and $\Sigma^+\setminus L(\mathcal A)$ as the image of $Q$.

Write $\operatorname{Loop}(u)=\exists u.\mathsf{Self}$ for the concept holding at a point $v$ exactly when $(v,v)\in u^{\mathcal I}$. Let $x^*$ be the language of zero or more copies of $x$. Use $\operatorname*{\sqcap}$ for indexed conjunction, with empty conjunctions equal to $\top$ and empty disjunctions equal to $\bot$. Define the auxiliary concept

$$
F_\Sigma=\forall x^*.\left(\neg\operatorname{Loop}(x)\sqcap\bigsqcup_{a\in\Sigma}\left(\operatorname*{\sqcap}_{b\in B}\operatorname{Loop}((a,b))\sqcap\operatorname*{\sqcap}_{(a',b)\in(\Sigma\setminus\{a\})\times B}\neg\operatorname{Loop}((a',b))\right)\right).
$$

The acceptance concept for these choices is

$$
C_{\mathcal A}=F_\Sigma\sqcap\forall P.M\sqcap\forall Q.\neg M.
$$

## Depends on

- [ALC with visibly pushdown path expressions](../alc-with-visibly-pushdown-path-expressions.md)
- [Visibly pushdown automata and visibly pushdown languages](../../../../TheoryOfComputation/automata-and-formal-languages/context-free-closure-pumping-and-extensions/visibly-pushdown-languages/visibly-pushdown-automata.md)

## Proof depends on

None.

## Sources

- B. Bednarczyk, "Exploring non-regular extensions of propositional dynamic logic with description-logics features", Logical Methods in Computer Science 20(2), paper 7 (2024), doi:10.46298/lmcs-20(2:7)2024, arXiv:2307.09913v5, Section 3, construction preceding Lemma 3.3, pp. 7:8–7:9.
