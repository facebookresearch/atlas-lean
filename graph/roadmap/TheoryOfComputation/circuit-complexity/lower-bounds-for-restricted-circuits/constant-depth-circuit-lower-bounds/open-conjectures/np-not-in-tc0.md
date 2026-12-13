# NP not in TC^0 (Constant-Depth Threshold Circuits)

It is conjectured that $\mathsf{NP}$ is not contained in nonuniform $\mathsf{TC}^0$, the class of languages with polynomial-size, constant-depth circuit families using unbounded fan-in majority gates; no separation is known even for $\mathsf{NEXP}$ in place of $\mathsf{NP}$.

A $\mathsf{TC}^0$ circuit family $(C_n)$ has, for some constants $d$ and $k$, circuits $C_n$ on $n$ inputs with at most $n^k$ gates and depth at most $d$, built from negations and unbounded fan-in $\wedge$, $\vee$ and $\mathrm{MAJ}$ gates, where $\mathrm{MAJ}(y_1, \dots, y_m) = 1$ exactly when $\sum_i y_i \ge m/2$. A language $L$ is in $\mathsf{TC}^0$ when some such family decides $L \cap \{0, 1\}^n$ for every $n$; no uniformity is required. Replacing $\mathrm{MAJ}$ by arbitrary linear threshold gates with integer weights of polynomially many bits gives the same class.

**Conjecture.** $\mathsf{NP} \not\subseteq \mathsf{TC}^0$.

Even $\mathsf{NEXP} \not\subseteq \mathsf{TC}^0$ is open, and so is the separation of $\mathsf{NEXP}$ from depth-two threshold circuits of polynomial size. Since $\mathsf{ACC}^0 \subseteq \mathsf{TC}^0$, the conjecture implies $\mathsf{NP} \not\subseteq \mathsf{ACC}^0$.

## Depends on

- [The complexity class NP](../../../../complexity-classes/the-classes-p-np-and-conp/np.md)

## Proof depends on

None.

## What would settle it

A proof is a language in $\mathsf{NP}$ with a superpolynomial lower bound for every constant depth of majority circuits; a negative answer is a proof that $\mathsf{NP} \subseteq \mathsf{TC}^0$, for example a $\mathsf{TC}^0$ family for SAT, which is $\mathsf{NP}$-complete under $\mathsf{AC}^0$ reductions (the Cook-Levin construction is computed by constant-depth circuits) while $\mathsf{TC}^0$ is closed under such reductions; completeness under general polynomial-time reductions would not suffice. Partial targets are $\mathsf{NEXP}$ lower bounds for depth-two threshold circuits, and wire lower bounds of $n^{1+\varepsilon}$ for depth-$d$ threshold circuits computing suitable problems, which Allender and Koucký and later Chen and Tell show would bootstrap to superpolynomial bounds.

## Status

As of 2026-12-12, the cited sources pose this as an open question in the versions cited; this page does not certify its present status. Impagliazzo, Paturi and Saks prove wire lower bounds of the form $n^{1+c\theta^{-d}}$ for parity on depth-$d$ threshold circuits; Kane and Williams prove superlinear gate and superquadratic wire lower bounds for explicit functions on depth-two threshold circuits and depth-three majority circuits; Williams separates $\mathsf{NEXP}$ from $\mathsf{ACC}^0$ circuits with a bottom layer of threshold gates ([page](../../../algorithmic-method-nqp-and-almost-everywhere-bounds/williams-acc-thr.md)).

## Sources

- R. Williams, "Nonuniform ACC circuit lower bounds", *Journal of the ACM* 61(1) (2014) 2:1-2:32, [doi:10.1145/2559903](https://doi.org/10.1145/2559903).
- D. M. Kane, R. Williams, "Super-linear gate and super-quadratic wire lower bounds for depth-two and depth-three threshold circuits", *STOC 2016*, 633-643, [doi:10.1145/2897518.2897636](https://doi.org/10.1145/2897518.2897636).
- R. Impagliazzo, R. Paturi, M. Saks, "Size-depth tradeoffs for threshold circuits", *SIAM Journal on Computing* 26(3) (1997) 693-707, [doi:10.1137/S0097539792282965](https://doi.org/10.1137/S0097539792282965).
- L. Chen, R. Tell, "Bootstrapping results for threshold circuits just beyond known lower bounds", *STOC 2019*, [doi:10.1145/3313276.3316333](https://doi.org/10.1145/3313276.3316333).
- E. Allender, M. Koucký, "Amplifying lower bounds by means of self-reducibility", *Journal of the ACM* 57(3) (2010), [doi:10.1145/1706591.1706594](https://doi.org/10.1145/1706591.1706594).
- M. Agrawal, E. Allender, S. Rudich, "Reductions in circuit complexity: an isomorphism theorem and a gap theorem", *Journal of Computer and System Sciences* (1998), [doi:10.1006/jcss.1998.1583](https://doi.org/10.1006/jcss.1998.1583). Completeness for NP under AC0 reductions.
- H. Vollmer, *Introduction to Circuit Complexity*, Springer (1999), [doi:10.1007/978-3-662-03927-4](https://doi.org/10.1007/978-3-662-03927-4). Threshold circuit classes and the equivalence of majority and weighted threshold gates.
