# HyperLTL alternation-level membership lies in Π¹₁

Fix a finite set $AP$ of atomic propositions and an integer $n\ge 1$. Use an effective coding of HyperLTL sentences over $AP$ by natural numbers, with decidable validity of codes and computable decoding. Call a sentence $\Sigma_n$ if its trace-quantifier prefix can be divided into $n$ successive blocks, allowing empty blocks, with existential quantifiers in odd-numbered blocks and universal quantifiers in even-numbered blocks, followed by a quantifier-free matrix. A set of natural numbers is $\Sigma^1_1$ if membership of a number $x$ can be expressed by existentially quantifying finitely many functions $\mathbb N\to\mathbb N$ and then evaluating a formula of first-order arithmetic over $(\mathbb N,0,1,+,\cdot,<)$ with those functions as parameters and $x$ as its only free number variable. Let $\Pi^1_1$ be the class of complements in $\mathbb N$ of $\Sigma^1_1$ sets. The set of valid codes of sentences that agree with some $\Sigma_n$ sentence on every trace set $T\subseteq(2^{AP})^\omega$ belongs to $\Pi^1_1$.

## Depends on

- [HyperLTL](../hyperltl.md)

## Proof depends on

- [HyperLTL satisfiability is in Σ¹₁](hyperltl-satisfiability-sigma-1-1/hyperltl-satisfiability-is-in-sigma-1-1.md)

## Sources

- M. Fortin, L. B. Kuijer, P. Totzke and M. Zimmermann, "HyperLTL Satisfiability Is Highly Undecidable, HyperCTL* is Even Harder", Logical Methods in Computer Science 21(1), 2025, article 3, doi:10.46298/lmcs-21(1:3)2025, arXiv:2303.16699v5, Sections 2.3 (definition of the first analytical level, p. 3:6), 4.1 (alternation levels, p. 3:10), and 4.2 (upper bound in the proof of Theorem 4.10, p. 3:17).
