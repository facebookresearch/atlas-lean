# For the PCP encoding, a finite successor path suffices

Let $P$ be a numerical Post correspondence instance, and let $(\Gamma_P,\varphi_P)$ be its three-variable modal encoding. Let $\mathsf A$ be a class of weakly saturated $\mathrm{FL}_{ew}$-chains with no uniform contraction bound. Then

$$
\Gamma_P\vdash_{K_{\mathsf A}}\varphi_P
\quad\Longleftrightarrow\quad
\Gamma_P\vdash_{\mathcal L_{\mathsf A}}\varphi_P.
$$

## Depends on

- [Three-variable modal encoding of a Post correspondence instance](pcp-modal-encoding.md)
- [Global consequence in many-valued Kripke models](global-consequence.md)
- [Classes with no uniform contraction bound](unbounded-noncontractivity.md)
- [Finite successor-path frames](successor-path-frames.md)

## Proof depends on

- [Directed trees determine global consequence](rooted-tree-countermodel.md)
- [The PCP parameter is constant on a rooted countermodel](constant-z.md)

## Expansion

A good expansion establishes the finite-height step used in the reduction (Lemma 3.4) for the relevant instances. In a finite-height tree countermodel, keep a path from the root to a terminal world. Record the preservation of $\square0$, $\square p$, and $\lozenge p$ for $p\in\{x,y,z\}$ under this restriction: at each nonterminal world, formula (1) makes the successor values of $p$ equal. These are the only modal subformulas to preserve.

## Sources

- A. Vidal, [“Undecidability and non-axiomatizability of modal many-valued logics”](https://doi.org/10.1017/jsl.2022.32), *Journal of Symbolic Logic* 87(4):1576–1605 (2022), published edition, §3, Lemma 3.8 and its proof (pp. 1589–1590).
