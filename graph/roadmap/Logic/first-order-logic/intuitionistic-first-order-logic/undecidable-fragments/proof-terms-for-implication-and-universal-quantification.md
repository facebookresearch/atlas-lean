# Proof terms for implication and universal quantification

Work with formulas built from atoms $P(x_1, \dots, x_k)$, $k \ge 0$, by implication and universal quantification, with object variables as the only terms, as in the [Mints hierarchy](mints-hierarchy-of-implicational-universal.md). Proofs are written as terms of an extended λ-calculus with two sorts of variables: the object variables $x, y, z, \dots$ of the formulas and the **proof variables** $X, Y, Z, \dots$. The **proof terms** are the proof variables, the abstractions $\lambda X {:} \varphi.\, M$ of a proof variable and $\lambda x\, M$ of an object variable, and the applications $M N$ of a proof term to a proof term and $M y$ of a proof term to an object variable. Application associates to the left, and proof terms and formulas are identified up to renaming of bound variables.

An **environment** $\Gamma$ consists of declarations $X : \varphi$, each giving a formula to a proof variable, with no proof variable declared twice. A judgment $\Gamma \vdash M : \varphi$ holds when it can be derived by the following rules:

- (Ax) $\Gamma, X : \varphi \vdash X : \varphi$;
- ($\to$I) from $\Gamma, X : \varphi \vdash M : \psi$ infer $\Gamma \vdash \lambda X {:} \varphi.\, M : \varphi \to \psi$;
- ($\to$E) from $\Gamma \vdash M : \varphi \to \psi$ and $\Gamma \vdash N : \varphi$ infer $\Gamma \vdash M N : \psi$;
- ($\forall$I) from $\Gamma \vdash M : \varphi$ infer $\Gamma \vdash \lambda x\, M : \forall x\, \varphi$, if $x$ is free in no formula declared in $\Gamma$;
- ($\forall$E) from $\Gamma \vdash M : \forall x\, \varphi$ infer $\Gamma \vdash M y : \varphi[x := y]$, for every object variable $y$.

A set of formulas serves as an environment by declaring its members with distinct proof variables.

## Depends on

- [Mints hierarchy of implicational-universal formulas](mints-hierarchy-of-implicational-universal.md)

## Sources

- Aleksy Schubert, Paweł Urzyczyn and Konrad Zdanowski, "On the Mints hierarchy in first-order intuitionistic logic", *Logical Methods in Computer Science* 12(4):11, 2016, doi:10.2168/LMCS-12(4:11)2016; read as arXiv:1610.02675v3, <https://arxiv.org/abs/1610.02675v3>: Section 2, the proof terms, the environments and the type-assignment rules of Figure 1 (pp. 3–4 of arXiv:1610.02675v3).
