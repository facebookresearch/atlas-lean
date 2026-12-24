# Buszkowski rule extensions describe recursively enumerable languages

**Theorem (Kanovich, Kuznetsov and Scedrov).** Let $M$ be a [recursively enumerable](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-recognizable-iff-re-pred.md) language over a finite alphabet $\Sigma$. Suppose $M$ does not contain the empty word, $\Sigma \subseteq \mathrm{Var}$ and $\mathrm{Var}\setminus\Sigma$ is infinite. Then there is a finite set $\mathcal R_M$ of [Buszkowski rules](buszkowski-rule-extensions.md) and an $s \in \mathrm{Var}$ such that, for every word $a_1\cdots a_n$ over $\Sigma$,

$$
a_1\cdots a_n\in M \quad\Longleftrightarrow\quad
\mathbf{L}^*+\mathcal R_M \vdash a_1,\ldots,a_n\to s.
$$

## Depends on

- [Lambek calculi extended by Buszkowski rules](buszkowski-rule-extensions.md)
- [Multi-stack recognizable predicates are exactly the r.e. predicates](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-recognizable-iff-re-pred.md)

## Proof depends on

- [Cut is admissible for Buszkowski rule extensions](cut-admissibility.md)
- [Unrestricted grammars generate exactly the recursively enumerable languages](../../../../../TheoryOfComputation/automata-and-formal-languages/context-sensitive-and-chomsky-hierarchy/chomsky-hierarchy/unrestricted-grammars-generate-exactly-the.md): existence of an unrestricted grammar for $M$.
- [A binary normal form for unrestricted grammar reachability](binary-grammar-normal-form.md): binary productions preserving the nonempty part of the language.

## Expansion

The remaining prerequisite is the rewrite-to-sequent correspondence for a grammar $G$ in this binary normal form. Suppose its symbols form a finite subset of $\mathrm{Var}$ with infinite complement. Writing $\Rightarrow_G^*$ for zero or more rewriting steps, the required result is that one finite set $\mathcal R_G$ of Buszkowski rules satisfies the following equivalence for every grammar symbol $X$ and every word $a_1\cdots a_n$ of grammar symbols, including the empty word:

$$
X\Rightarrow_G^* a_1\cdots a_n \quad\Longleftrightarrow\quad
\mathbf{L}^*+\mathcal R_G\vdash a_1,\ldots,a_n\to X.
$$

## Sources

- M. Kanovich, S. Kuznetsov and A. Scedrov, "Undecidability of the Lambek calculus with a relevant modality", *Formal Grammar 2015/2016*, LNCS 9804, 240–256, 2016, [doi:10.1007/978-3-662-53042-9_14](https://doi.org/10.1007/978-3-662-53042-9_14). Authors' copy [arXiv:1601.06303v4](https://arxiv.org/abs/1601.06303v4), §3, Theorem 3, pp. 6–10, including the binary grammar definition and footnote 1 on p. 7.
- W. Buszkowski, "Lambek Calculus with Nonlogical Axioms", in *Language and Grammar*, CSLI Lecture Notes 168, 77–93, 2005. [Author's copy](https://buszko.web.amu.edu.pl/NONLOG1.pdf), §3, pp. 11–12 (binary grammars with lexical rules and their generation of empty-word-free r.e. languages, cited as [3] by Kanovich, Kuznetsov and Scedrov).
