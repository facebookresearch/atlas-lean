# Bulk relaxation of the eigenvector moment flow at optimal time, as a statement

Let $n\in\mathbb N$ and let $\alpha,\varepsilon>0$ be arbitrarily small, and set $t=N^{-1+\varepsilon}$. There is $\omega_0>0$ such that, whenever $0<\xi<\omega<\omega_0$, the matrix path lies in $A_1(\mathbf q,\omega,\xi,N)$ and the source's hypothesis (7.17) holds, a solution $f$ of the eigenvector moment flow with that initial matrix and path satisfies, for some $c>0$ and all large enough $N$,

$$\sup_{\boldsymbol\eta:\,N(\boldsymbol\eta)=n,\ \boldsymbol\eta\subset[\![\alpha N,(1-\alpha)N]\!]}|f_t(\boldsymbol\eta)-1|\le CN^{-c}.$$

## Depends on

- [Dyson eigenvector flow and the Bourgade–Yau eigenvector moment flow](dyson-eigenvector-flow-and-moment-flow.md)
- [Duality and reversibility of the eigenvector moment flow](eigenvector-moment-flow-duality-and-reversibility.md)

## Proof depends on

- [Finite speed of propagation for the eigenvector moment flow, as a statement](finite-speed-of-propagation-for-the-moment-flow.md)
- [Flattened short-range dynamics estimate, as a statement](flattened-short-range-dynamics-estimate.md)
- The localized maximum principle, which runs the argument of the global relaxation inside a bulk window that finite speed of propagation keeps separated from the edge; this graph has no page for that step.

## Expansion

Break the proof down: state the localized maximum principle in a bulk window, the way the finite-speed estimate confines the dynamics to it, and the use of the flattened estimate as the input that makes the time scale $N^{-1+\varepsilon}$ possible.

## Sources

- P. Bourgade and H.-T. Yau, *The eigenvector moment flow and local quantum unique ergodicity*, *Communications in Mathematical Physics* 350 (2017), no. 1, 231–278, [DOI](https://doi.org/10.1007/s00220-016-2627-6); read in [arXiv:1312.1301v6](https://arxiv.org/abs/1312.1301) of 10 January 2016, §7, Theorem 7.4 with (7.16), resting on §6 and Lemma 7.3. The published version's numbering and text were not checked.
