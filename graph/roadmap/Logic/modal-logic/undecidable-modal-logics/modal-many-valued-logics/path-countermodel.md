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
- [Safe many-valued Kripke model](safe-kripke-model.md)

## Expansion

- Prove that $\Gamma_P\vdash_{K_{\mathsf A}}\varphi_P$ implies $\Gamma_P\vdash_{\mathcal L_{\mathsf A}}\varphi_P$ (Vidal, 2022, proof of Lemma 3.8).
- Prove that if a [safe $A$-Kripke model](safe-kripke-model.md) $M$ on a directed tree with root $u$, $A \in \mathsf A$, satisfies $\Gamma_P$ at every world and has $e(u,\varphi_P) < 1$, then $u$ has finite height (Vidal, 2022, Lemma 3.4).
- Define, for such a model $M$, the path submodel $M'$: its worlds are $v_1 = u$ and, for each $i$, $v_{i+1}$ a successor of $v_i$ if $v_i$ has one and $v_{i+1} = v_i$ otherwise, with the accessibility relation and the evaluation of $M$ restricted to them (Vidal, 2022, proof of Lemma 3.8).
- Prove that the frame of $M'$ is isomorphic to a [finite successor-path frame](successor-path-frames.md) (Vidal, 2022, proof of Lemma 3.8).
- Prove that at every world of $M$ with successors, the formulas $\neg\square 0\to(\square p\leftrightarrow\lozenge p)$ of $\Gamma_P$ give each variable $p \in \{x,y,z\}$ one common value at all of its successors (Vidal, 2022, proof of Lemma 3.8).
- Prove that the formulas $\square 0$, $\square p$ and $\lozenge p$, $p \in \{x,y,z\}$, take the same value at each world of $M'$ as in $M$ (Vidal, 2022, proof of Lemma 3.8).
- Prove that every subformula of $\Gamma_P \cup \{\varphi_P\}$ takes the same value at each world of $M'$ as in $M$ (Vidal, 2022, proof of Lemma 3.8).

## Sources

- A. Vidal, [“Undecidability and non-axiomatizability of modal many-valued logics”](https://doi.org/10.1017/jsl.2022.32), *Journal of Symbolic Logic* 87(4):1576–1605 (2022), published edition, §3, Lemma 3.8 and its proof (pp. 1589–1590).
