# Adorned pre-models and well-foundedness for the linear-time μ-calculus

Let $\mathcal{P}$ be a finite set of atomic propositions, and let $\varphi$ be a [closed](closed.md) [linear-time μ-calculus formula](linear-mu-formula.md) over $\mathcal{P}$ (in positive normal form, writing bound fixpoint variables in named form $\mu X.\psi(X)$ and $\nu X.\psi(X)$ for unfolding substitution $\psi(\sigma X.\psi(X))$).

The **Fischer-Ladner closure** $\mathrm{cl}(\varphi)$ of $\varphi$ is the least set of closed formulas containing $\varphi$ such that:

- if $\psi \wedge \xi \in \mathrm{cl}(\varphi)$ or $\psi \vee \xi \in \mathrm{cl}(\varphi)$, then $\psi \in \mathrm{cl}(\varphi)$ and $\xi \in \mathrm{cl}(\varphi)$;
- if $\bigcirc \psi \in \mathrm{cl}(\varphi)$, then $\psi \in \mathrm{cl}(\varphi)$;
- if $\mu X.\psi(X) \in \mathrm{cl}(\varphi)$, then $\psi(\mu X.\psi(X)) \in \mathrm{cl}(\varphi)$;
- if $\nu X.\psi(X) \in \mathrm{cl}(\varphi)$, then $\psi(\nu X.\psi(X)) \in \mathrm{cl}(\varphi)$.

An **atom** of $\varphi$ is a subset $\mathbf{a} \subseteq \mathrm{cl}(\varphi)$ satisfying:

- $\bot \notin \mathbf{a}$, and if $\top \in \mathrm{cl}(\varphi)$ then $\top \in \mathbf{a}$;
- for every $P \in \mathcal{P}$, at most one of $P$ and $\neg P$ belongs to $\mathbf{a}$;
- if $\psi \wedge \xi \in \mathrm{cl}(\varphi)$, then $\psi \wedge \xi \in \mathbf{a}$ iff $\psi \in \mathbf{a}$ and $\xi \in \mathbf{a}$;
- if $\psi \vee \xi \in \mathrm{cl}(\varphi)$, then $\psi \vee \xi \in \mathbf{a}$ iff $\psi \in \mathbf{a}$ or $\xi \in \mathbf{a}$;
- if $\mu X.\psi(X) \in \mathrm{cl}(\varphi)$, then $\mu X.\psi(X) \in \mathbf{a}$ iff $\psi(\mu X.\psi(X)) \in \mathbf{a}$;
- if $\nu X.\psi(X) \in \mathrm{cl}(\varphi)$, then $\nu X.\psi(X) \in \mathbf{a}$ iff $\psi(\nu X.\psi(X)) \in \mathbf{a}$.

Write $\mathrm{at}(\varphi)$ for the set of atoms of $\varphi$.

A **choice function** for $\varphi$ is a function $\rho$ defined on all disjunctions $\psi \vee \xi \in \mathrm{cl}(\varphi)$ such that $\rho(\psi \vee \xi) \in \{\psi, \xi\}$ for each disjunction (the empty map when $\mathrm{cl}(\varphi)$ contains no disjunction). An **adorned atom** of $\varphi$ is a pair $(\mathbf{a}, \rho)$ of an atom $\mathbf{a} \in \mathrm{at}(\varphi)$ and a choice function $\rho$ such that whenever $\psi \vee \xi \in \mathbf{a}$, $\rho(\psi \vee \xi) \in \mathbf{a}$. Write $\mathrm{adat}(\varphi)$ for the set of adorned atoms of $\varphi$.

An **adorned pre-model** of $\varphi$ is an infinite sequence $\pi : \mathbb{N} \to \mathrm{adat}(\varphi)$, written $\pi(i) = (\mathbf{a}_i, \rho_i)$, such that:

- $\varphi \in \mathbf{a}_i$ for some $i \in \mathbb{N}$;
- for every $i \in \mathbb{N}$, if $\bigcirc \psi \in \mathbf{a}_i$ then $\psi \in \mathbf{a}_{i+1}$.

Given an adorned pre-model $\pi$ with $\pi(i) = (\mathbf{a}_i, \rho_i)$, the **derivation relation** $\vdash$ on pairs $(\theta, i) \in \mathrm{cl}(\varphi) \times \mathbb{N}$ is defined by:

- if $\psi \vee \xi \in \mathbf{a}_i$ and $\rho_i(\psi \vee \xi) = \theta$, then $(\psi \vee \xi, i) \vdash (\theta, i)$;
- if $\psi \wedge \xi \in \mathbf{a}_i$, then $(\psi \wedge \xi, i) \vdash (\psi, i)$ and $(\psi \wedge \xi, i) \vdash (\xi, i)$;
- if $\bigcirc \psi \in \mathbf{a}_i$, then $(\bigcirc \psi, i) \vdash (\psi, i + 1)$;
- if $\mu X.\psi(X) \in \mathbf{a}_i$, then $(\mu X.\psi(X), i) \vdash (\psi(\mu X.\psi(X)), i)$;
- if $\nu X.\psi(X) \in \mathbf{a}_i$, then $(\nu X.\psi(X), i) \vdash (\psi(\nu X.\psi(X)), i)$.

A least fixpoint formula $\mu X.\psi(X) \in \mathrm{cl}(\varphi)$ is **regenerated** from position $i \in \mathbb{N}$ to position $j \in \mathbb{N}$ (where $i = j$ is permitted) if there is a finite sequence $(\theta_1, i_1), \dots, (\theta_k, i_k)$ with $k > 1$ such that $\theta_1 = \theta_k = \mu X.\psi(X)$, $i_1 = i$, $i_k = j$, $(\theta_l, i_l) \vdash (\theta_{l+1}, i_{l+1})$ for $1 \le l < k$, and $\mu X.\psi(X)$ is a subformula of $\theta_l$ for every $1 \le l \le k$. The adorned pre-model $\pi$ is **well-founded** if there is no least fixpoint formula $\mu X.\psi(X) \in \mathrm{cl}(\varphi)$ and infinite sequence $i_0, i_1, \dots \in \mathbb{N}$ such that $\mu X.\psi(X)$ is regenerated from $i_r$ to $i_{r+1}$ for every $r \in \mathbb{N}$.

## Depends on

- [Formulas of the linear-time μ-calculus](linear-mu-formula.md)
- [Closed linear μ-calculus formula](closed.md)

## Proof depends on

None.

## Sources

- M. Y. Vardi, "A temporal fixpoint calculus", in *Proceedings of the 15th ACM SIGPLAN-SIGACT Symposium on Principles of Programming Languages (POPL 1988)*, ACM, 1988, pp. 250-259, [doi:10.1145/73560.73582](https://doi.org/10.1145/73560.73582); read in the [author's copy](https://www.cs.rice.edu/~vardi/papers/popl88rj.pdf), Section 3, pp. 6-8 (specialized to the future-only logic $\nu\mathrm{TL}$; literal consistency and the constants $\bot, \top$ are stated explicitly, and the disjunction clause corrects the printed $\psi \wedge \xi \in \mathbf{a}$ typo on p. 7 to $\psi \vee \xi \in \mathbf{a}$).
