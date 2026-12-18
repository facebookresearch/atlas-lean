# Smooth and strongly finitely witnessable many-sorted theories

In many-sorted first-order logic, a theory $T$ is smooth on sorts $S$ if every model of a quantifier-free formula can be replaced by one of arbitrary larger cardinalities on $S$, and strongly finitely witnessable on $S$ if a witness function forces minimal finite $S$-interpretations under every per-sort arrangement.

Let $\Sigma = (\Sigma_S, \Sigma_F, \Sigma_P)$ be a many-sorted first-order signature, let $S \subseteq \Sigma_S$ be a set of sorts, and let $T$ be a $\Sigma$-theory. Following Jovanović and Barrett (2010, Definition 3), given a finite set of variables $V = \bigcup_{\sigma \in S} V_\sigma$ with $V_\sigma = \mathrm{vars}_\sigma(V)$, a *(many-sorted) arrangement* $\delta_V$ over $V$ is a conjunction $\bigwedge_{\sigma \in S} \delta_\sigma$ induced by a family of per-sort equivalence relations $\{E_\sigma \subseteq V_\sigma \times V_\sigma\}_{\sigma \in S}$, where

$$
\delta_\sigma := \bigwedge_{(x, y) \in E_\sigma} (x = y) \;\wedge\; \bigwedge_{(x, y) \in (V_\sigma \times V_\sigma) \setminus E_\sigma} (x \ne y).
$$

**Definition (Ranise–Ringeissen–Zarba; Jovanović–Barrett; Casal–Rasga).**

1. *Smoothness (Ranise–Ringeissen–Zarba 2005, Definition 7):* $T$ is *smooth with respect to $S$* if for every quantifier-free $\Sigma$-formula $\varphi$, every $T$-interpretation $\mathcal{A}$ satisfying $\varphi$, and every family of cardinals $\{\kappa_\sigma\}_{\sigma \in S}$ satisfying $\kappa_\sigma \ge |\sigma^{\mathcal{A}}|$ for all $\sigma \in S$, there exists a $T$-interpretation $\mathcal{B}$ satisfying $\varphi$ such that $|\sigma^{\mathcal{B}}| = \kappa_\sigma$ for every $\sigma \in S$.
2. *Finite witnessability (Ranise–Ringeissen–Zarba 2005):* $T$ is *finitely witnessable with respect to $S$* if there exists a computable function $\mathrm{wit}$ mapping every quantifier-free $\Sigma$-formula $\varphi$ to a quantifier-free $\Sigma$-formula $\psi = \mathrm{wit}(\varphi)$ such that:
   - $\varphi$ is $T$-equivalent to $\exists \bar{w}\, \psi$, where $\bar{w} = \mathrm{vars}(\psi) \setminus \mathrm{vars}(\varphi)$ consists of fresh variables; and
   - if $\psi$ is $T$-satisfiable, then there exists a $T$-interpretation $\mathcal{A}$ satisfying $\psi$ such that $\sigma^{\mathcal{A}} = \mathrm{vars}_\sigma(\psi)^{\mathcal{A}}$ for every $\sigma \in S$.
3. *Strong finite witnessability (Jovanović–Barrett 2010, Definition 6, where it is called "finitely witnessable"; named "strongly finitely witnessable" in Casal–Rasga 2018):* $T$ is *strongly finitely witnessable with respect to $S$* if $\mathrm{wit}$ satisfies the first condition above (with fresh variables $\bar{w} = \mathrm{vars}(\psi) \setminus \mathrm{vars}(\varphi)$) together with the arrangement-preserving witness property: for every quantifier-free $\Sigma$-formula $\varphi$, every finite set of variables $V$ of sorts in $S$, and every many-sorted arrangement $\delta_V$ over $V$, if $\mathrm{wit}(\varphi) \wedge \delta_V$ is $T$-satisfiable, then there exists a $T$-interpretation $\mathcal{A}$ satisfying $\mathrm{wit}(\varphi) \wedge \delta_V$ such that $\sigma^{\mathcal{A}} = \mathrm{vars}_\sigma(\mathrm{wit}(\varphi) \wedge \delta_V)^{\mathcal{A}}$ for every $\sigma \in S$.

## Depends on

- [Arrangements of shared variables in theory combination](../../satisfiability-modulo-theories/arrangements-of-shared-variables-in-theory.md)

## Proof depends on

- [Arrangements of shared variables in theory combination](../../satisfiability-modulo-theories/arrangements-of-shared-variables-in-theory.md)

## Sources

- S. Ranise, C. Ringeissen, and C. G. Zarba, "Combining data structures with nonstably infinite theories using many-sorted logic", in *FroCoS 2005*, LNCS 3717, Springer, 2005, pp. 48–64, [doi:10.1007/11559306_3](https://doi.org/10.1007/11559306_3) (Definition 7 and Section 3: smoothness and finite witnessability).
- D. Jovanović and C. Barrett, "Polite theories revisited", in *LPAR-17*, LNCS 6397, Springer, 2010, pp. 402–416, [doi:10.1007/978-3-642-16242-8_29](https://doi.org/10.1007/978-3-642-16242-8_29), author's copy [https://theory.stanford.edu/~barrett/pubs/JB10-LPAR.pdf](https://theory.stanford.edu/~barrett/pubs/JB10-LPAR.pdf) (Section 2, Definition 3: many-sorted per-sort arrangements; Section 3, Definition 6: revised arrangement-preserving finite witnessability).
- F. Casal and J. Rasga, "Many-sorted equivalence of shiny and strongly polite theories", *Journal of Automated Reasoning* 60(2):221–236, 2018, [doi:10.1007/s10817-017-9411-y](https://doi.org/10.1007/s10817-017-9411-y) (Section 2: "strongly finitely witnessable" terminology and comparison).
