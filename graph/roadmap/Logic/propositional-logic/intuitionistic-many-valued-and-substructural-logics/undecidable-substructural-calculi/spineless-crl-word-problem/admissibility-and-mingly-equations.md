# Admissibility of simple equations in counter machines and mingly equations

Let $\mathtt{M} = (\mathtt{R}_k, \mathtt{Q}, \mathtt{P}, q_f)$ be an [and-branching $k$-counter machine](and-branching-counter-machines.md) and let $[D] : x_1 \cdots x_n \leq \bigvee_{d \in D} x_1^{d(1)} \cdots x_n^{d(n)}$ be an $n$-variable [simple equation](../simple-and-spineless-equations-over.md).

**Ambient equation steps.** The relation $\leq^D$ on $A_{\mathtt{M}}$ is the smallest relation containing

$$
\mathbf{t}_n^{\mathbf{1}} \leq \bigvee_{d \in D} \mathbf{t}_n^d
$$

for all $\mathbf{t}_n = (t_1, \dots, t_n) \in ((\mathtt{Q} \cup \mathtt{R}_k)^*)^n$ and closed under multiplication ($v \leq w \implies v x \leq w x$) and join ($v \leq w \implies v \vee s \leq w \vee s$) for all $x, s \in A_{\mathtt{M}}$. The relation $\leq_{D\mathtt{M}}$ is the smallest $\{\cdot, \vee\}$-compatible preorder on $A_{\mathtt{M}}$ containing $\mathtt{P} \cup {\leq^D}$, and $\mathrm{Acc}(D\mathtt{M}) := \{u \in A_{\mathtt{M}} : \exists \mathtt{u}_f \in \mathtt{Fin}(\mathtt{M}),\; u \leq_{D\mathtt{M}} \mathtt{u}_f\}$. The frame $\mathbf{W}_{D\mathtt{M}} = (W_{\mathtt{M}}, W_{\mathtt{M}}, N_{D\mathtt{M}}, \cdot, 1)$ is defined identically to the [machine residuated frame](machine-residuated-frame.md) $\mathbf{W}_{\mathtt{M}}$ except that $x \mathrel{N_{D\mathtt{M}}} y \iff x \cdot y \in \mathrm{Acc}(D\mathtt{M})$.

**Register-restricted steps.** Restricting the tuple $\mathbf{t}_n$ above to register words $\mathbf{x}_n \in (\mathtt{R}_k^*)^n$ defines the relation $\leq^{D\mathtt{R}}$ (smallest relation containing $\mathbf{x}_n^{\mathbf{1}} \leq \bigvee_{d \in D} \mathbf{x}_n^d$ for all $\mathbf{x}_n \in (\mathtt{R}_k^*)^n$ and closed under multiplication and join), the smallest compatible preorder $\leq_{D\mathtt{R}\mathtt{M}}$ containing $\mathtt{P} \cup {\leq^{D\mathtt{R}}}$, and $\mathrm{Acc}(D\mathtt{R}\mathtt{M}) := \{u \in A_{\mathtt{M}} : \exists \mathtt{u}_f \in \mathtt{Fin}(\mathtt{M}),\; u \leq_{D\mathtt{R}\mathtt{M}} \mathtt{u}_f\}$. These sets always satisfy $\mathrm{Acc}(\mathtt{M}) \subseteq \mathrm{Acc}(D\mathtt{R}\mathtt{M}) \subseteq \mathrm{Acc}(D\mathtt{M})$.

**Admissibility.** The simple equation $[D]$ is:

- *admissible* in $\mathtt{M}$ if $\mathrm{Acc}(\mathtt{M}) = \mathrm{Acc}(D\mathtt{M})$,
- *register-admissible* in $\mathtt{M}$ if $\mathrm{Acc}(\mathtt{M}) = \mathrm{Acc}(D\mathtt{R}\mathtt{M})$, and
- *state-admissible* in $\mathtt{M}$ if $\mathrm{Acc}(D\mathtt{R}\mathtt{M}) = \mathrm{Acc}(D\mathtt{M})$.

Thus $[D]$ is admissible in $\mathtt{M}$ if and only if it is both register-admissible and state-admissible in $\mathtt{M}$.

**Mingly equations.** An $n$-variable simple equation $[D]$ is *mingly* if there exists a one-variable monoidal substitution $\boldsymbol{\sigma}$ (mapping each $x_i$ to a power of a single variable $x$) and an integer $\lambda > 1$ such that $\boldsymbol{\sigma}(\mathbf{x}_n^{\mathbf{1}}) = x^\lambda$ and $\boldsymbol{\sigma}(\mathbf{x}_n^d) = x$ for every $d \in D$ (so $\boldsymbol{\sigma}[D]$ is $x^\lambda \leq \bigvee_{d \in D} x$, equivalent over $\mathsf{RL}$ to the $\lambda$-mingle inequality $x^\lambda \leq x$). Otherwise $[D]$ is *non-mingly*.

## Depends on

- [And-branching counter machines](and-branching-counter-machines.md)
- [Residuated frame and acceptance quasiequations of an and-branching counter machine](machine-residuated-frame.md)
- [Simple and spineless equations over commutative residuated lattices](../simple-and-spineless-equations-over.md)

## Proof depends on

None.

## Sources

- Nikolaos Galatos and Gavin St. John, "Most simple extensions of $\mathsf{FL_e}$ are undecidable", *The Journal of Symbolic Logic* 87(3):1156–1200, 2022, doi:10.1017/jsl.2021.46 (not read; unverified); read as arXiv:2005.00645v1, <https://arxiv.org/abs/2005.00645v1>: Section 6 of arXiv:2005.00645v1.
