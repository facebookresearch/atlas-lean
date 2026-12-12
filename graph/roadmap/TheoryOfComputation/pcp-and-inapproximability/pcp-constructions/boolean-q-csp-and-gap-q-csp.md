# Boolean q-CSP instances and gap q-CSP

Let $q \in \mathbb{N}$. A *Boolean $q$-ary constraint satisfaction problem ($q\mathrm{CSP}$) instance* $\varphi$ on $n \in \mathbb{N}$ Boolean variables is a finite nonempty collection of $m \ge 1$ Boolean functions $\varphi_1, \dots, \varphi_m : \{0, 1\}^n \to \{0, 1\}$ (called *constraints*) such that each $\varphi_i$ depends on at most $q$ coordinates: for every $i \in \{1, \dots, m\}$, there exist $k \le q$, indices $j_1, \dots, j_k \in \{1, \dots, n\}$, and a predicate $f_i : \{0, 1\}^k \to \{0, 1\}$ such that

$$
\varphi_i(u) = f_i(u_{j_1}, \dots, u_{j_k}) \quad \text{for all } u \in \{0, 1\}^n.
$$

The *size* of $\varphi$ is $m$, the number of constraints. An assignment $u \in \{0, 1\}^n$ *satisfies* $\varphi_i$ if $\varphi_i(u) = 1$. The *value* of $\varphi$ is the maximum fraction of constraints simultaneously satisfied:

$$
\mathrm{val}(\varphi) := \max_{u \in \{0, 1\}^n} \frac{1}{m} \sum_{i=1}^m \varphi_i(u).
$$

The instance $\varphi$ is *satisfiable* if $\mathrm{val}(\varphi) = 1$.

For $q \in \mathbb{N}$ and $\rho \le 1$, the promise problem *$\rho\text{-}\mathrm{GAP}\,q\mathrm{CSP}$* is the pair $(L_{\mathrm{yes}}, L_{\mathrm{no}})$ of disjoint sets of Boolean $q\mathrm{CSP}$ instances given by

- $L_{\mathrm{yes}} = \{\varphi : \mathrm{val}(\varphi) = 1\}$,
- $L_{\mathrm{no}} = \{\varphi : \mathrm{val}(\varphi) < \rho\}$.

The promise problem $\rho\text{-}\mathrm{GAP}\,q\mathrm{CSP}$ is *$\mathrm{NP}$-hard* if for every language $L \in \mathrm{NP}$ there exists a polynomial-time computable function $f$ mapping bitstrings to encodings of Boolean $q\mathrm{CSP}$ instances such that $x \in L \implies \mathrm{val}(f(x)) = 1$ and $x \notin L \implies \mathrm{val}(f(x)) < \rho$.

## Remarks

The source's claims beyond the statement above. Arora and Barak (Chapter 11, Section 11.3, Note 1, p. 209) state: "We define the size of a $q\mathrm{CSP}$ instance $\varphi$ to be $m$, the number of constraints it has. Because variables not used by any constraints are redundant, we always assume $n \le qm$. Note that a $q\mathrm{CSP}$ instance over $n$ variables with $m$ constraints can be described using $O(mnq2^q)$ bits."

## Depends on

- [The complexity class NP](../../complexity-classes/the-classes-p-np-and-conp/np.md)
- [Polynomial-time computable functions](../../complexity-classes/the-classes-p-np-and-conp/is-poly-time.md)

## Sources

- Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*, Cambridge University Press, 2009, Chapter 11, Section 11.3: Definition 11.11 ($q\mathrm{CSP}$), Note 1, and Definition 11.13 ($\rho\text{-}\mathrm{GAP}\,q\mathrm{CSP}$); read in the authors' Chapter 11 PDF ([ab_pcpchap.pdf](https://theory.cs.princeton.edu/complexity/ab_pcpchap.pdf), pp. 209–210).
