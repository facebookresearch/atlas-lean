# Long normal forms of proof terms

In the [proof-term calculus](proof-terms-for-implication-and-universal-quantification.md), the proof terms in **long normal form**, or **lnf**, of a type in an environment $\Gamma$ are defined inductively:

- an object abstraction $\lambda x\, N$, of type $\forall x\, \varphi$ in $\Gamma$, is an lnf when its body $N$ is an lnf of type $\varphi$ in $\Gamma$;
- a proof abstraction $\lambda X {:} \varphi.\, N$, of type $\varphi \to \psi$ in $\Gamma$, is an lnf when its body $N$ is an lnf of type $\psi$ in $\Gamma, X : \varphi$;
- an application $X N_1 \dots N_n$ of a proof variable $X$ to $n \ge 0$ arguments is an lnf when the application has an atomic type in $\Gamma$ and each argument $N_i$ is either an object variable or an lnf in $\Gamma$.

A **long normal proof** of $\varphi$ in an environment $\Gamma$ is an lnf $N$ with $\Gamma \vdash N : \varphi$.

## Depends on

- [Proof terms for implication and universal quantification](proof-terms-for-implication-and-universal-quantification.md)

## Sources

- Aleksy Schubert, Paweł Urzyczyn and Konrad Zdanowski, "On the Mints hierarchy in first-order intuitionistic logic", *Logical Methods in Computer Science* 12(4):11, 2016, doi:10.2168/LMCS-12(4:11)2016; read as arXiv:1610.02675v3, <https://arxiv.org/abs/1610.02675v3>: Section 2, the proof terms in long normal form (p. 4 of arXiv:1610.02675v3).
