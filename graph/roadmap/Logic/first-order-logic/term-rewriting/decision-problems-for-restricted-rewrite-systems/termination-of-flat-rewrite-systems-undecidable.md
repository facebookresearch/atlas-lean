# Termination of flat rewrite systems is undecidable

Whether a finite flat term rewriting system, one whose rules have both sides of height at most one, is terminating is undecidable.

**Theorem (Barguñó, Godoy, Huntingford and Tiwari).** For a finite signature $\Sigma$, let $T(\Sigma, X)$ be the set of terms over $\Sigma$ and the set $X = \{x_0, x_1, \dots\}$ of variables. A finite [term rewriting system](../../automated-deduction/term-rewriting-systems.md) $R$ over $\Sigma$ is *terminating* if its rewrite relation $\to_R$ on $T(\Sigma, X)$ is [terminating](../abstract-reduction-system.md): there is no infinite sequence $s_0 \to_R s_1 \to_R s_2 \to_R \cdots$ of terms of $T(\Sigma, X)$. Then the set of pairs $(\Sigma, R)$ of a finite signature $\Sigma$ and a finite [flat term rewriting system](flat-term-rewriting-system.md) $R$ over $\Sigma$ such that $R$ is terminating is not decidable (Theorem 8.2 of the source).

The page assumes that the variables are $x_0, x_1, \dots$, one for each natural number, that the function symbols of every signature are taken from a fixed set $\{g_0, g_1, \dots\}$, one for each natural number, and that the pairs $(\Sigma, R)$, with $\Sigma$ given by its symbols and their arities, are coded by natural numbers through a coding computable in both directions: the code of a pair is computable from the pair, and from a number one can compute whether it codes a pair and, if it does, the pair. A set of pairs is *decidable* when the set of codes of its members is [decidable by a multi-stack machine](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md).

## Remarks

The source states: "**Theorem 8.2.** *Termination of flat TRS is undecidable.*" (p. 19), after "Combining Theorem 8.1 with Lemmas 3.2 and 3.3, we have the following result." (p. 19). Its definitions read: "A signature $\Sigma$ is a (finite) set of function symbols with arity" and "A term rewrite system (TRS) $R$ over $\Sigma$ is a finite set of rewrite rules over $\Sigma$. We often assume $\Sigma$ as implicit when talking about a TRS $R$." (p. 3), and "A TRS $R$ is terminating from $s$ if there are no $R$-derivations, $s \to_R s_1 \to_R \cdots$ with infinitely many rewrite steps. If $R$ is terminating from every term, then $R$ is said to be terminating." (p. 4).

The source fixes no set of variables, no supply of function symbols and no coding of instances; the page adds the variables $x_0, x_1, \dots$, the symbols $g_0, g_1, \dots$ and the coding above, and takes the signature as part of an instance. The source states: "non-termination (and non-termination modulo) of a TRS does not depend on symbols in the signature that do not occur in the rules." (p. 5).

The source's claims beyond the statement above. "In this section, we show that innermost termination of flat TRS modulo permutative theories is decidable. In sharp contrast, general termination is undecidable for flat TRS (Section 8)." (p. 10); "**Theorem 4.10.** *Termination (innermost termination) of a right-flat TRS $R$ modulo a permutative theory $E$ from a given term is decidable.*" (p. 10); "**Theorem 6.4.** *Termination and innermost termination are both decidable for rewriting with right-shallow right-linear TRS modulo permutative theories.*" (p. 14).

## Depends on

- [Flat term rewriting system](flat-term-rewriting-system.md)
- [Term rewriting systems](../../automated-deduction/term-rewriting-systems.md)
- [Abstract reduction system](../abstract-reduction-system.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Termination of shallow rewrite systems is undecidable](termination-of-shallow-rewrite-systems-undecidable.md)
- [Replacing a non-constant ground proper subterm of left-hand sides by a new constant preserves termination](replacing-ground-subterms-of-left-hand-sides.md)
- [Replacing a non-constant ground proper subterm of right-hand sides by a new constant preserves termination](replacing-ground-subterms-of-right-hand-sides.md)
- [Flattening turns a shallow rewrite system into a flat one](flattening-a-shallow-rewrite-system.md)

## Sources

- L. Barguñó, G. Godoy, E. Huntingford and A. Tiwari, "Termination of Rewriting with Right-Flat Rules Modulo Permutative Theories", *Logical Methods in Computer Science* 6(3:8), 2010, pp. 1–20, <https://doi.org/10.2168/LMCS-6(3:8)2010>; read in the journal's PDF, which is the file of [arXiv:1006.0706v3](https://arxiv.org/abs/1006.0706v3) and carries the journal's page numbers: Section 2, pp. 3–4 (signatures, term rewrite systems, termination and flat systems), Section 3, pp. 5–7 (the independence from unused symbols, steps a) and b), and Lemmas 3.2 and 3.3), Theorem 4.10, p. 10, the opening of Section 5, p. 10, Theorem 6.4, p. 14, and Section 8, pp. 16–19 (Theorem 8.2 and its derivation from Theorem 8.1 and Lemmas 3.2 and 3.3).
