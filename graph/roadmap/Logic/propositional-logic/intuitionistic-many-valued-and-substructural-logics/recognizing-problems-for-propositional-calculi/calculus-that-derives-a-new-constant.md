# A calculus that derives a new constant exactly when a formula is a theorem

Adding one rule and some new constants to a Hilbert-type calculus turns the question whether a formula $F$ is a theorem into the question whether a fixed constant is a theorem.

**Setting.** Let $C$ be a [Hilbert-type calculus](hilbert-type-calculi-and-their-theorems.md) over a propositional language $L$, and let $F$ be a formula over $L$ with variables among the distinct variables $X_1,\dots,X_n$, $n\ge0$. Let $L'$ be $L$ with $n+1$ new constants $c,c_1,\dots,c_n$, and let $F^{c}$ be the formula over $L'$ obtained from $F$ by replacing each $X_i$ by $c_i$; it has no variables. Let $C_F$ be the Hilbert-type calculus over $L'$ whose axioms are those of $C$ and whose rules are those of $C$ and the rule $F^{c}/c$.

**Lemma.** $c\in\mathrm{Thm}(C_F)$ if and only if $F\in\mathrm{Thm}(C)$. Both hold exactly when $F^{c}\in\mathrm{Thm}(C_F)$, and exactly when $F^{c}$ is a theorem of $C$ taken over the language $L'$.

## Depends on

- [Propositional Hilbert-type calculi and their theorems](hilbert-type-calculi-and-their-theorems.md)

## Proof depends on

- [Propositional Hilbert-type calculi and their theorems](hilbert-type-calculi-and-their-theorems.md)

## Proof sketch

If $F\in\mathrm{Thm}(C)$, then $F\in\mathrm{Thm}(C_F)$. The theorems of $C_F$ are closed under substitutions over $L'$, so $F^{c}\in\mathrm{Thm}(C_F)$, and the new rule gives $c$. In the same way $F^{c}$ is a theorem of $C$ over $L'$, and every such theorem is one of $C_F$.

For the converse, let $h$ map each formula over $L'$ to the formula over $L$ obtained by replacing $c_i$ by $X_i$ for every $i$ and $c$ by $F$. For a formula $A$ over $L$ and a substitution $\sigma$ over $L'$, $h(A\sigma)=A\rho$ with $\rho(X)=h(\sigma(X))$. So $h$ takes instances of the axioms and rules of $C$ to instances of the same axioms and rules over $L$. It takes the new rule, whose only instance is $F^{c}/c$, to the inference from $F$ to $F$. By induction $h(A)\in\mathrm{Thm}(C)$ for every $A\in\mathrm{Thm}(C_F)$, and $h(c)=F=h(F^{c})$.

## Sources

- M. Baaz and R. Zach, "Effective Finite-Valued Approximations of General Propositional Logics", in A. Avron, N. Dershowitz and A. Rabinovich (eds.), *Pillars of Computer Science*, Lecture Notes in Computer Science 4800, Springer, 2008, pp. 107–129, <https://doi.org/10.1007/978-3-540-78127-1_7>, Proposition 20 of arXiv:1908.01200v1 (not read; unverified): the construction in its proof.
