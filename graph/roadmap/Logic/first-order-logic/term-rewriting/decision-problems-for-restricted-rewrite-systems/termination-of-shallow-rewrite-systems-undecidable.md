# Termination of shallow rewrite systems is undecidable

Whether a finite shallow term rewriting system is terminating, that is, admits no infinite chain of rewrite steps, is undecidable.

**Theorem (Barguñó, Godoy, Huntingford and Tiwari).** For a finite signature $\Sigma$, let $T(\Sigma, X)$ be the set of terms over $\Sigma$ and the set $X = \{x_0, x_1, \dots\}$ of variables. A finite [term rewriting system](../../automated-deduction/term-rewriting-systems.md) $R$ over $\Sigma$ is *terminating* if its rewrite relation $\to_R$ on $T(\Sigma, X)$ is [terminating](../abstract-reduction-system.md): there is no infinite sequence $s_0 \to_R s_1 \to_R s_2 \to_R \cdots$ of terms of $T(\Sigma, X)$. Then the set of pairs $(\Sigma, R)$ of a finite signature $\Sigma$ and a finite [shallow term rewriting system](shallow-term-rewriting-system.md) $R$ over $\Sigma$ such that $R$ is terminating is not decidable (Theorem 8.1 of the source).

The page assumes that the variables are $x_0, x_1, \dots$, one for each natural number, that the function symbols of every signature are taken from a fixed set $\{g_0, g_1, \dots\}$, one for each natural number, and that the pairs $(\Sigma, R)$, with $\Sigma$ given by its symbols and their arities, are coded by natural numbers through a coding computable in both directions: the code of a pair is computable from the pair, and from a number one can compute whether it codes a pair and, if it does, the pair. A set of pairs is *decidable* when the set of codes of its members is [decidable by a multi-stack machine](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md).

## Remarks

The source states: "**Theorem 8.1.** *Termination of shallow TRS is undecidable.*" (p. 18). Its definitions read: "A signature $\Sigma$ is a (finite) set of function symbols with arity" and "A term rewrite system (TRS) $R$ over $\Sigma$ is a finite set of rewrite rules over $\Sigma$. We often assume $\Sigma$ as implicit when talking about a TRS $R$." (p. 3), and "A TRS $R$ is terminating from $s$ if there are no $R$-derivations, $s \to_R s_1 \to_R \cdots$ with infinitely many rewrite steps. If $R$ is terminating from every term, then $R$ is said to be terminating." (p. 4).

The source fixes no set of variables, no supply of function symbols and no coding of instances; the page adds the variables $x_0, x_1, \dots$, the symbols $g_0, g_1, \dots$ and the coding above, and takes the signature as part of an instance. The source states: "non-termination (and non-termination modulo) of a TRS does not depend on symbols in the signature that do not occur in the rules." (p. 5).

## Depends on

- [Shallow term rewriting system](shallow-term-rewriting-system.md)
- [Term rewriting systems](../../automated-deduction/term-rewriting-systems.md)
- [Abstract reduction system](../abstract-reduction-system.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The Post correspondence problem is undecidable](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/exists-not-tm2-decidable-pcp.md)
- [Instances with nonempty words](../../../../TheoryOfComputation/undecidable-problems/post-correspondence-problem/nonempty-words.md)

## Sources

- L. Barguñó, G. Godoy, E. Huntingford and A. Tiwari, "Termination of Rewriting with Right-Flat Rules Modulo Permutative Theories", *Logical Methods in Computer Science* 6(3:8), 2010, pp. 1–20, <https://doi.org/10.2168/LMCS-6(3:8)2010>; read in the journal's PDF, which is the file of [arXiv:1006.0706v3](https://arxiv.org/abs/1006.0706v3) and carries the journal's page numbers: Section 2, pp. 3–4 (signatures, term rewrite systems, termination and shallow systems), Section 3, p. 5 (the independence from unused symbols, in the proof of Lemma 3.1), and Section 8, pp. 16–19 (the Post correspondence problem restricted to nonempty strings, and Theorem 8.1 with its proof).
