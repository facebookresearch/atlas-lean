# Polynomial identity testing problems (ACIT, AFIT, SDIT, and hitting sets)

**Division-free arithmetic circuits and formulas.** Over an integral domain $I$ (in particular $\mathbb{Z}$ or a field $\mathbb{F}$), a division-free arithmetic circuit $C$ on input variables $x_1, \dots, x_n$ is a directed acyclic graph whose input gates (in-degree $0$) are labeled by variables from $\{x_1, \dots, x_n\}$ or constants from $I$, whose internal gates are labeled by $+$, $-$, or $\times$ (allowing multiplication by constants from $I$), and which has a designated output gate. The *size* $|C|$ of $C$ is the number of gates of $C$ (input gates included) together with the bit-lengths of all constants appearing in $C$ (over $\mathbb{Z}$, constants are encoded in binary). An *arithmetic formula* is an arithmetic circuit in which every gate has fan-out at most $1$.

**Formal polynomial semantics.** Each gate of a division-free arithmetic circuit $C$ inductively computes a formal polynomial in $I[x_1, \dots, x_n]$: an input gate labeled $x_i$ computes the variable $x_i$, a constant gate computes that constant, and a $+$, $-$, or $\times$ gate computes the sum, difference, or product of the polynomials computed by its incoming gates. Write $p_C(x_1, \dots, x_n) \in I[x_1, \dots, x_n]$ for the polynomial computed by the output gate of $C$. Two polynomials $p, q \in I[x_1, \dots, x_n]$ are *identically equal*, denoted $p \equiv q$, if every monomial has the same coefficient in $p$ and in $q$; in particular, $p \equiv 0$ means all coefficients of $p$ are $0$.

**Arithmetic circuit complexity.** Over an integral domain $I$, the *arithmetic circuit complexity* of a polynomial $q(x_1, \dots, x_n) \in I[x_1, \dots, x_n]$ is the minimum size of a division-free arithmetic circuit $C$ over $I$ such that $p_C(\vec{a}) = q(\vec{a})$ for every $\vec{a} \in I^n$.

**Arithmetic circuits with divisions over $\mathbb{Q}$.** An arithmetic circuit $C$ over $\mathbb{Q}$ with divisions allows, in addition to $+$, $-$, and $\times$, binary division gates $\div$ and rational constants (encoded by binary numerator and denominator, counted in $|C|$). Whenever no division gate on which the output depends computes the identically zero denominator, $C$ computes a rational function $f / g$ with $f, g \in \mathbb{Z}[x_1, \dots, x_n]$ and $g \not\equiv 0$. Such a circuit $C$ *computes an integer polynomial* $h \in \mathbb{Z}[x_1, \dots, x_n]$ if $f \equiv g \cdot h$; $C$ is *defined at* $\vec{a} \in \mathbb{Z}^n$ if no division gate on which the output depends divides by $0$ when evaluated at $\vec{a}$.

**White-box polynomial identity testing problems.** In the *white-box* model, an explicit description of the input circuit, formula, or matrix is given to the algorithm. The following decision problems are defined over $\mathbb{Z}$ (and analogously for ACIT and AFIT over a specified integral domain or field):

- **Arithmetic Circuit Identity Testing ($\mathrm{ACIT}$):** Given a division-free arithmetic circuit $C$ computing a polynomial $p(x_1, \dots, x_n)$, decide whether $p \equiv 0$.
- **Arithmetic Formula Identity Testing ($\mathrm{AFIT}$):** Given a division-free arithmetic formula $F$ computing a polynomial $p(x_1, \dots, x_n)$, decide whether $p \equiv 0$.
- **Symbolic Determinant Identity Testing ($\mathrm{SDIT}$):** Given an $n \times n$ matrix $A$ whose entries lie in $\mathbb{Z} \cup \{x_1, \dots, x_n\}$, decide whether $\det(A) \equiv 0$.

**Black-box model and hitting sets.** In the *black-box* model, the algorithm does not inspect the circuit's gates; its only access to a circuit from a class $\mathcal{M}$ of $n$-variate polynomials over a field $\mathbb{F}$ is by querying the value of the computed polynomial at chosen points (over $\mathbb{F}$, or over an extension field of $\mathbb{F}$ when $\mathbb{F}$ is finite). A subset $H \subseteq \mathbb{F}^n$ is a *hitting set* for $\mathcal{M}$ if for every nonzero polynomial $f \in \mathcal{M}$ there exists $a \in H$ with $f(a) \ne 0$.

## Depends on

- [Arithmetic circuit](../../algebraic-complexity/arithmetic-circuits/arithmetic-circuit.md): the base straight-line circuit type, here augmented with constant bit-lengths in the size measure, formal polynomial semantics, and optional division gates over $\mathbb{Q}$
- [Circuit evaluation](../../algebraic-complexity/arithmetic-circuits/evaluate-3.md)

## Proof depends on

None.

## Remarks

The source's claims beyond the statement above. Kabanets and Impagliazzo (§2.3, pp. 12–13 of the author's copy) note that formal identity $p_C \equiv q$ and functional agreement on $I^n$ are equivalent when $I$ is an infinite integral domain such as $\mathbb{Z}$ or $\mathbb{Q}$, while differing over finite fields, and that for a circuit $C$ with divisions over $\mathbb{Q}$ computing an integer polynomial $h$, $f(\vec{a}) / g(\vec{a}) = h(\vec{a})$ at every $\vec{a} \in \mathbb{Z}^n$ with $g(\vec{a}) \ne 0$. Shpilka and Yehudayoff (Chapter 1, §1.1, p. 3, and Chapter 4, p. 53 of the authors' copy) give $x^2 - x$ over $\mathbb{F}_2$ as an example that vanishes as a function without being the zero polynomial, and observe (Chapter 4, p. 53) that every deterministic black-box PIT algorithm for a circuit class $\mathcal{M}$ is non-adaptive and produces a hitting set for $\mathcal{M}$.

## Sources

- V. Kabanets and R. Impagliazzo, "Derandomizing Polynomial Identity Tests Means Proving Circuit Lower Bounds", *Computational Complexity* 13(1–2) (2004), 1–46, <https://doi.org/10.1007/s00037-004-0182-6> (not read; unverified), read as the author's copy dated 12 December 2003 (<https://www2.cs.sfu.ca/~kabanets/papers/poly_derand.pdf>), whose page numbers are used: §2.3, pp. 12–13 (division-free circuits, formulas, size with constant bit-lengths, formal vs functional semantics, arithmetic circuit complexity, circuits with divisions over $\mathbb{Q}$); §2.4, Definition 2.19, p. 15 (ACIT, AFIT, SDIT); §3.1, p. 19 (note that $|C|$ is at least the number of inputs). Convention note: unlike the linked [Arithmetic circuit](../../algebraic-complexity/arithmetic-circuits/arithmetic-circuit.md) page, where constants and inputs are free and size counts only internal gates, this definition follows Kabanets and Impagliazzo in counting input gates and constant bit-lengths in $|C|$.
- A. Shpilka and A. Yehudayoff, "Arithmetic Circuits: A Survey of Recent Results and Open Questions", *Foundations and Trends in Theoretical Computer Science* 5(3–4) (2010), 207–388, <https://doi.org/10.1561/0400000039> (not read; unverified), read as the authors' copy dated 10 March 2011 (<https://www.cs.tau.ac.il/~shpilka/publications/SY10.pdf>), whose page numbers are used: §1.1, Definition 1.1, pp. 2–3 (measuring circuit size by the number of edges); Chapter 4, pp. 53–55 (white-box vs black-box PIT); §4.1, p. 55 (hitting sets).
