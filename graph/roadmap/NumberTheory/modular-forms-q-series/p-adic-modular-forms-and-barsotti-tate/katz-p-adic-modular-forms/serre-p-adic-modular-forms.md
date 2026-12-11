# Serre's p-adic modular forms and weight space

A Serre $p$-adic modular form is a formal power series $f \in \mathbb{Q}_p[[q]]$ arising as the uniform $p$-adic limit of the $q$-expansions of classical rational modular forms of increasing weights, with its weight lying in the $p$-adic weight space $\mathcal{W}_p = \varprojlim_n \mathbb{Z}/((p-1)p^n\mathbb{Z})$.

**Definition (Weight space and Serre $p$-adic modular forms).** Let $p$ be a prime. Define the **$p$-adic weight space**

$$
\mathcal{W}_p := \begin{cases} \varprojlim_{n \ge 1} \mathbb{Z} / \bigl((p - 1) p^n \mathbb{Z}\bigr) \cong \mathbb{Z}_p \times \mathbb{Z}/(p - 1)\mathbb{Z} & \text{if } p \text{ is odd,} \\ \mathbb{Z}_2 & \text{if } p = 2, \end{cases}
$$

in which $\mathbb{Z}$ embeds densely. Endow $\mathbb{Q}_p[[q]]$ with the $p$-adic sup norm $v_p(\sum_{n \ge 0} a_n q^n) = \inf_{n \ge 0} v_p(a_n)$. A formal power series $f = \sum_{n=0}^{\infty} a_n q^n \in \mathbb{Q}_p[[q]]$ is a **Serre $p$-adic modular form** (of tame level $1$) if there exists a sequence of classical holomorphic modular forms $f_i \in M_{k_i}(\mathrm{SL}_2(\mathbb{Z}), \mathbb{Q})$ whose $q$-expansions converge uniformly to $f$ in $v_p$, i.e. $\lim_{i \to \infty} v_p(f - f_i) = +\infty$.

By Serre's weight-convergence theorem (1973, Théorème 1), if $f \ne 0$, then the sequence of classical weights $k_i \in \mathbb{Z}$ necessarily converges in $\mathcal{W}_p$ to a unique limit $k \in \mathcal{W}_p$ (the **weight** of $f$). For example, the non-holomorphic weight-$2$ Eisenstein series $E_2(q) = 1 - 24\sum_{n \ge 1} \sigma_1(n) q^n$ is a Serre $p$-adic modular form of weight $2$ for every prime $p$: the limit $\lim_{r \to \infty} E_{2 + (p-1)p^r}$ equals the $p$-stabilization $E_2^*(q) = (E_2(q) - p\,E_2(q^p))/(1 - p)$, and $E_2$ itself is $p$-adic modular because the shift operator $V(f)(q) = f(q^p)$ preserves Serre $p$-adic modular forms ($E_2 = \sum_{m \ge 0} p^m (1 - p) V^m E_2^*$).

## Depends on

- [Katz algebraic modular forms and the q-expansion principle](katz-algebraic-modular-forms.md)
- [Hasse invariant as a mod-p modular form](hasse-invariant-modular-form.md)
- [The p-adic numbers](../../../p-adic-numbers/p-adic-numbers.md)
- [The p-adic integers](../../../p-adic-numbers/p-adic-integers.md)

## Proof depends on

- [Hasse invariant as a mod-p modular form](hasse-invariant-modular-form.md)
- [The p-adic integers](../../../p-adic-numbers/p-adic-integers.md)

## Sources

- Jean-Pierre Serre, *Formes modulaires et fonctions zêta $p$-adiques*, in *Modular Functions of One Variable III*, Lecture Notes in Mathematics 350, Springer, 1973, §1, Théorème 1 and Théorème 2, pp. 191–268, <https://doi.org/10.1007/978-3-540-37802-0_4>.
