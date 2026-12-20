# Boolean gap q-CSP is NP-hard

There exist constants $q \in \mathbb{N}$ and $\rho \in (0, 1)$ such that the Boolean constraint satisfaction promise problem $\rho\text{-}\mathrm{GAP}\,q\mathrm{CSP}$ is $\mathrm{NP}$-hard: for every language $L \in \mathrm{NP}$, there exists a polynomial-time computable function $f$ mapping bitstrings to encodings of Boolean $q\mathrm{CSP}$ instances such that

- if $x \in L$, then $\mathrm{val}(f(x)) = 1$ (all constraints in $f(x)$ are simultaneously satisfiable);
- if $x \notin L$, then $\mathrm{val}(f(x)) < \rho$ (every Boolean assignment satisfies strictly fewer than a $\rho$ fraction of the constraints of $f(x)$).

## Proof sketch

Apply [The PCP theorem with perfect completeness and soundness 1/2](pcp-theorem-perfect-completeness.md) to the $\mathrm{NP}$-complete language 3-SAT ([3SAT is NP-complete](../../../np-completeness/satisfiability/boolean-satisfiability-optimization-and-non-tautology/3-satisfiability/sat3-dec-np-complete.md)) to obtain a single universal constant $q \in \mathbb{N}$, a constant $c \in \mathbb{N}$, and a non-adaptive polynomial-time verifier $V$ for 3-SAT using $r(n) \le c \lceil \log_2(n + 1) \rceil$ uniformly random coins and at most $q$ queries, with completeness $1$ and soundness at most $1/2$. Given any $L \in \mathrm{NP}$, compose its polynomial-time reduction to 3-SAT with the map sending a 3-SAT instance $y \in \{0, 1\}^n$ to the Boolean $q\mathrm{CSP}$ instance $\varphi = \{V_{y, \omega}\}_{\omega \in \{0, 1\}^{r(n)}}$ with $m = 2^{r(n)} = \mathrm{poly}(n)$ constraints, where the variables are the proof positions queried across all coin strings (at most $q \cdot 2^{r(n)} = \mathrm{poly}(n)$ variables) and $V_{y, \omega}$ evaluates $V$'s decision predicate on the at most $q$ bits queried for coins $\omega$. Since $V$ runs in polynomial time, $\varphi$ is computable in polynomial time; if $x \in L$ then $\mathrm{val}(\varphi) = 1$, and if $x \notin L$ then $\mathrm{val}(\varphi) \le 1/2 < 3/4$, proving that $\frac{3}{4}\text{-}\mathrm{GAP}\,q\mathrm{CSP}$ is $\mathrm{NP}$-hard.

In Section 11.3.1 (p. 210), Arora and Barak conclude the same reduction for $\rho = 1/2$, which slips slightly against their own Definition 11.13 (p. 210), where no-instances require the strict inequality $\mathrm{val}(\varphi) < \rho$. Because a soundness-$1/2$ verifier guarantees only $\mathrm{val}(\varphi) \le 1/2$, the argument directly proves NP-hardness of $\rho\text{-}\mathrm{GAP}\,q\mathrm{CSP}$ for every $\rho \in (1/2, 1)$; this proof sketch takes $\rho = 3/4$ for that reason.

## Remarks

The source's claims beyond the statement above. In Chapter 11, Section 11.3.1 (pp. 210–211), Arora and Barak show that the perfect-completeness PCP theorem (Theorem 11.5, on [The PCP theorem with perfect completeness and soundness 1/2](pcp-theorem-perfect-completeness.md)), MAX-3SAT hardness of approximation (Theorem 11.9, related to [Gap 3SAT is NP-hard](gap-3sat-is-np-hard.md)), and NP-hardness of Boolean $\rho\text{-}\mathrm{GAP}\,q\mathrm{CSP}$ (Theorem 11.14, above) are mutually equivalent.

## Depends on

- [Boolean q-CSP instances and gap q-CSP](boolean-q-csp-and-gap-q-csp.md)

## Proof depends on

- [The PCP theorem with perfect completeness and soundness 1/2](pcp-theorem-perfect-completeness.md)
- [3SAT is NP-complete](../../../np-completeness/satisfiability/boolean-satisfiability-optimization-and-non-tautology/3-satisfiability/sat3-dec-np-complete.md)

## Informally uses

- [Gap 3SAT is NP-hard](gap-3sat-is-np-hard.md)

## Sources

- Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*, Cambridge University Press, 2009, Chapter 11, Section 11.3.1: Theorem 11.14 and the proof of equivalence with Theorem 11.5 and Theorem 11.9; read in the authors' Chapter 11 PDF ([ab_pcpchap.pdf](https://theory.cs.princeton.edu/complexity/ab_pcpchap.pdf), pp. 210–211).
