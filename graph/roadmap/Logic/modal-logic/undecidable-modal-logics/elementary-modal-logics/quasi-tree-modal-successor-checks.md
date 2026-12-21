# Positive modal successor checks in the quasi-tree search

Let $\varphi$ be a finite unimodal formula of length $n=|\varphi|$, and let $k$ be an integer with $0\le k\le n$. Take subsets $t,s_1,\ldots,s_k$ of $\operatorname{Sub}(\varphi)$ and a family $A\subseteq\mathcal{P}(\operatorname{Sub}(\varphi))$, where $\mathcal{P}$ denotes the power set. The positive modal successor checks pass exactly when both conditions hold: for each $\Diamond\psi\in t$, there is an index $1\le i\le k$ with $\psi\in s_i$; and for each $\Box\psi\in t\cup\bigcup_{a\in A}a$, every index $1\le i\le k$ satisfies $\psi\in s_i$.

## Depends on

- [Subformula type of a world](unimodal-subformula-type.md)

## Proof depends on

None.

## Sources

- J. Michaliszyn, J. Otop and P. Witkowski, “Satisfiability vs. Finite Satisfiability in Elementary Modal Logics”, GandALF 2012, EPTCS 96 (2012), 141–154, doi:10.4204/EPTCS.96.11, §5.3, proof of Lemma 11, p. 152 (successor guesses and modal checks).
