# Sacks splitting theorem

Every c.e. set splits into two disjoint c.e. sets neither of which computes a given noncomputable set below the halting problem; in particular every noncomputable c.e. degree is the join of two strictly smaller incomparable c.e. degrees.

**Theorem (Sacks, 1963).** Fix an acceptable numbering $(\varphi_e)_{e \in \mathbb{N}}$ of the partial computable functions and let $W_e = \operatorname{dom} \varphi_e$; a set $A \subseteq \mathbb{N}$ is c.e. if $A = W_e$ for some $e$, and $\le_T$, $\equiv_T$ denote Turing reducibility and equivalence. Let $A$ be a c.e. set and let $C$ be a noncomputable set with $C \le_T K$, where $K$ is the halting set. Then there are c.e. sets $A_0$ and $A_1$ with $A_0 \cap A_1 = \emptyset$, $A_0 \cup A_1 = A$, and $C \not\le_T A_0$ and $C \not\le_T A_1$.

Taking $C = A$ for a noncomputable c.e. set $A$: since $A_0, A_1 \le_T A$ and $A \le_T A_0 \oplus A_1$, the degrees of $A_0$ and $A_1$ are strictly below that of $A$, and they are incomparable, since $A_0 \le_T A_1$ would give $A \le_T A_1$.

## Expansion

The proof is a finite-injury priority argument. Enumerate $A$ and put each new element into exactly one of $A_0$, $A_1$; for each $e$ and $i \in \{0,1\}$ the requirement $R_{e,i}$ asks that $\Phi_e^{A_i} \ne C$. Using a computable approximation $C_s \to C$ (Shoenfield's limit lemma), measure the length of agreement $\ell(e,i,s)$ between $\Phi_e^{A_i}$ and $C$ at stage $s$, and let $R_{e,i}$ restrain $A_i$ below the use of these computations, sending new elements of $A$ to the other half. If some requirement had unbounded length of agreement, the restraint would make $A_i$ computations stable, and $C$ would be computable, a contradiction; so each requirement acts finitely often and injury is finite.

Key unstated prerequisites needed before this node is ready for formalization:

- Shoenfield's limit lemma, giving a computable approximation of $C$ from $C \le_T K$
- Use principle for oracle computations: a converged computation $\Phi_e^{X}(n)$ depends only on $X$ below its use
- The finite-injury priority method with lengths of agreement

## Depends on

- [The Friedberg–Muchnik theorem](../friedberg-muchnik.md)
- [Turing degree of a predicate](../turing-degrees-and-the-turing-jump/turing-degree-of.md)
- [Σ₁ is the class of recursively enumerable predicates](../arithmetical-hierarchy/sigma-one-eq-re.md)

## Proof depends on

- [The Friedberg–Muchnik theorem](../friedberg-muchnik.md)
- [Turing degree of a predicate](../turing-degrees-and-the-turing-jump/turing-degree-of.md)
- [Σ₁ is the class of recursively enumerable predicates](../arithmetical-hierarchy/sigma-one-eq-re.md)
- [Shoenfield limit lemma](../structure-of-the-turing-degrees/shoenfield-limit-lemma.md)

## Sources

- G. E. Sacks, "On the degrees less than 0′", *Annals of Mathematics* (2) 77 (1963), 211–231, [https://doi.org/10.2307/1970214](https://doi.org/10.2307/1970214) (the splitting theorem).
- R. I. Soare, *Recursively Enumerable Sets and Degrees*, Perspectives in Mathematical Logic, Springer, 1987, [https://doi.org/10.1007/978-3-662-02460-7](https://doi.org/10.1007/978-3-662-02460-7) (the Sacks splitting theorem, in the chapter on the finite injury priority method).
