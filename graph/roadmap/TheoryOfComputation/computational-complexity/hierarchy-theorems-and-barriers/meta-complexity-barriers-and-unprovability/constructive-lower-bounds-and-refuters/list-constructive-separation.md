# Constructive separations with list-refuters

Let $f : \{0,1\}^* \to \{0,1\}$ and let
$\mathcal{C}$ be a complexity class. There is a $\mathsf{P}$-constructive separation of
$f \notin \mathcal{C}$ with list-refuters when for every algorithm $A$ computable in
$\mathcal{C}$ there is a $\mathsf{P}$-list-refuter for $f$ against $A$: a deterministic
polynomial-time algorithm that on input $1^n$ outputs a list of strings in $\{0,1\}^n$, at least
one of which is a counterexample, for infinitely many $n$.

## Sources

- L. Chen, C. Jin, R. Santhanam and R. Williams, "Constructive Separations and Their Consequences", TheoretiCS 3 (2024), arXiv:2203.14379v5, Section 1.2, before Theorem 1.7.
