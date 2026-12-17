# The integer-pair structure for the Kim–Roush reduction

An integer-pair structure is a structure $S$ with universe $\mathbb Z^2$ and componentwise addition $+$. Its unary predicate $\mathcal Z$ holds on $(m,n)$ exactly when $n=0$, and its binary predicate $\mathcal W$ holds on $((m,n),(r,s))$ exactly when $m=s$ and $n=r$. Its binary relation $D$ satisfies $D((m,1),(n,r))$ exactly when $n=mr$, for all $m,n,r\in\mathbb Z$. The values of $D$ on inputs whose first pair has second coordinate different from $1$ are unrestricted.

In the language with the single named parameter $e=(0,1)$, the terms are variables, the constant $e$, and sums of terms. The atomic formulas are $u=v$, $\mathcal Z(u)$, $\mathcal W(u,v)$, and $D(u,v)$ for terms $u,v$, where equality is equality of pairs. Positive existential sentences are formulas with no free variables formed from these atoms by conjunction, disjunction, and existential quantification over pairs. The positive existential theory with parameter $e$ is the set of these sentences that are true in $S$.

## Depends on

None.

## Proof depends on

None.

## Sources

- Kirsten Eisenträger, "Hilbert's tenth problem for function fields of characteristic zero", Model Theory with Applications to Algebra and Analysis, Cambridge University Press (2008), doi:10.1017/CBO9780511735219.008; arXiv:math/0610162v1, §4.1, pp. 8–9.
