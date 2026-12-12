# Finite speed of propagation for the eigenvector moment flow, as a statement

Fix $\alpha,\varepsilon>0$ and let the eigenvalue path satisfy the rigidity condition of the source with exponent $\omega$, with short-range cutoff $\ell$ chosen so that $N^\omega\ll\ell$ and $\ell>Nt$. Write $r^s_t(\boldsymbol\eta,\boldsymbol\xi)$ for the transition kernel of the short-range dynamics and $d$ for the distance between configurations. Then, for every $D>0$,

- uniformly in $\boldsymbol\eta$ supported in the bulk $[\![\alpha N,(1-\alpha)N]\!]$ and in $t>0$, $d(\boldsymbol\eta,\boldsymbol\xi)>N^\varepsilon\ell$ implies $\mathbb P\bigl(r^s_t(\boldsymbol\eta,\boldsymbol\xi)>e^{-N^{\varepsilon/2}}\bigr)=O(N^{-D})$;
- uniformly in $\boldsymbol\eta$ supported in $[\![1,N]\!]$ and in $t>0$, the same bound holds once $d(\boldsymbol\eta,\boldsymbol\xi)>N^{1/3+\varepsilon}\ell^{2/3}$.

The probability is over the Dyson Brownian motion.

## Depends on

- [Dyson eigenvector flow and the Bourgade–Yau eigenvector moment flow](dyson-eigenvector-flow-and-moment-flow.md)
- [Duality and reversibility of the eigenvector moment flow](eigenvector-moment-flow-duality-and-reversibility.md)

## Proof depends on

- The source's construction of weight functions adapted to the eigenvalue path and its estimates on the short-range generator, which this graph has no pages for.

## Expansion

Break the proof down: state the short-range dynamics and its cutoff, the weight functions the source builds along the path, and the energy estimate that turns them into the two distance thresholds.

## Sources

- P. Bourgade and H.-T. Yau, *The eigenvector moment flow and local quantum unique ergodicity*, *Communications in Mathematical Physics* 350 (2017), no. 1, 231–278, [DOI](https://doi.org/10.1007/s00220-016-2627-6); read in [arXiv:1312.1301v6](https://arxiv.org/abs/1312.1301) of 10 January 2016, §6, Lemma 6.2 with its two parts and (6.4). The published version's numbering and text were not checked.
