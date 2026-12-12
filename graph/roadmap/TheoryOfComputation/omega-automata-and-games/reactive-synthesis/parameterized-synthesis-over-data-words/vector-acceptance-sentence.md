# Order-free sentences for vector-game acceptance conditions

For a parameterized vector game $G=(A,B,F)$, its acceptance condition can be written as a sentence of $\mathrm{FO}_A[\sim]$. Let $L=\{0,\ldots,B\}^A$ and $T=\{\mathrm s,\mathrm e,\mathrm{se}\}$. Write $\psi_{B,\ell}(y)$ for the test that the action counts in the class of $y$, truncated at $B$, form the vector $\ell$. For an acceptance pattern $\kappa\in F$, let $(\bowtie,n)_{\kappa,\ell,\theta}$ be its test on the number of type-$\theta$ tokens at $\ell$, with $\bowtie$ either $=$ or $\ge$.

The sentence is a disjunction over $\kappa\in F$. The disjunct for $\kappa$ is the conjunction, over all $\ell\in L$ and $\theta\in T$, of the clauses

$$
\exists^{\bowtie n}y\,\bigl(\theta(y)\land\psi_{B,\ell}(y)\bigr),
$$

using the test $(\bowtie,n)_{\kappa,\ell,\theta}$ in each clause. Thus “exactly” or “at least” counts distinct process elements of the indicated type and profile. This formula reads the acceptance condition on configurations; it does not quantify over strategies.

## Depends on

- [First-order logic on process executions](first-order-execution-logic.md)
- [Parameterized vector games on bounded action counts](parameterized-vector-games.md)

## Proof depends on

None.

## Sources

- B. Bérard, B. Bollig, M. Lehaut and N. Sznajder, [Parameterized Synthesis for Fragments of First-Order Logic over Data Words](https://doi.org/10.1007/978-3-030-45231-5_6), FoSSaCS 2020, §4.1 (the profile test) and §4.2, Lemma 11; [full version](https://arxiv.org/abs/1910.14294v1), Appendix C.2, construction in the proof of Lemma 22.
