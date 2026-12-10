# Hilbert derivability in IK

The relation $\Gamma\vdash_{\mathrm{IK}}\varphi$ is $\Gamma\vdash_E\varphi$ in the CK Hilbert calculus with the following three additional axiom schemata:

$$
\begin{aligned}
N_\Diamond\colon&\quad \Diamond\bot\to\bot,\\
C_\Diamond\colon&\quad \Diamond(\varphi\vee\psi)\to(\Diamond\varphi\vee\Diamond\psi),\\
I_{\Diamond\Box}\colon&\quad (\Diamond\varphi\to\Box\psi)\to\Box(\varphi\to\psi).
\end{aligned}
$$

The schemata range over the same formulas as in CK. The intuitionistic propositional axiom instances, $K_\Box$ and $K_\Diamond$, the assumption rule, modus ponens and theorem-only necessitation are unchanged. Write $\vdash_{\mathrm{IK}}\varphi$ for $\varnothing\vdash_{\mathrm{IK}}\varphi$. In the theorem-only presentation of IK, the axiom instances are the initial theorems and modus ponens and necessitation are the closure rules. Its axiom $\neg\Diamond\bot$ is $N_\Diamond$ in the chosen syntax.

## Depends on

- [Hilbert derivability in CK and its axiom extensions](ck-derivability.md)
- [Intuitionistic modal formulas](formula.md)

## Proof depends on

None.

## Sources

- J. de Groot, I. Shillito and R. Clouston, [*Semantical Analysis of Intuitionistic Modal Logics between CK and IK*](https://doi.org/10.1109/LICS65433.2025.00020), LICS 2025, §I (axiom schemata), Definition III.1 (contextual rules), §V, opening paragraph (IK as the extension by all three schemata); [arXiv:2408.00262v3](https://arxiv.org/pdf/2408.00262v3), PDF pp. 1, 3, 5.
- A. K. Simpson, [*The Proof Theory and Semantics of Intuitionistic Modal Logic*](https://www.cs.cmu.edu/afs/cs.cmu.edu/Web/People/fp/courses/15816-s10/papers/Simpson94.pdf), PhD thesis, University of Edinburgh, 1994, §3.3, Figure 3–6, printed p. 52 (theorem-only axioms 0–5 and rules MP and Nec).
