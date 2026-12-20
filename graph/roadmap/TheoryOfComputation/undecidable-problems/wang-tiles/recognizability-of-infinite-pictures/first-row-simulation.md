# Simulating infinite words in the first row

Fix $\Sigma=\{a,b\}$. For $w\in\Sigma^\omega$, let $w^a$ be the picture with first row $w$ and all higher rows filled with $a$. For $W\subseteq\Sigma^\omega$, put $W^a=\{w^a:w\in W\}$.

If a Büchi Turing machine accepts $W$ and every run of that machine is complete and nonoscillating, a finite Büchi tiling system recognizes $W^a$. Büchi acceptance for the machine requires a complete nonoscillating run visiting accepting states infinitely often.

For the indexed machines $\mathcal M_z$ with $1'$-acceptance and Büchi tiling systems $T_z$ over $\Sigma$, Finkel gives an injective computable $K:\mathbb N\to\mathbb N$ with

$$
L^B(T_{K(z)})=L(\mathcal M_z)^a\qquad (z\in\mathbb N).
$$

## Depends on

- [One-prime acceptance of infinite words by Turing machines](one-prime-acceptance.md)
- [Infinite pictures over a finite alphabet](infinite-pictures.md)
- [Büchi acceptance of infinite pictures](buchi-recognition.md)

## Proof depends on

- [Equivalence of one-prime and Büchi acceptance for word machines](one-prime-and-buchi-word-machines.md)
- [Normalization of runs of infinite-word Turing machines](normalization-of-infinite-word-machine-runs.md)

## Expansion

Lemma 5.4 simulates a Büchi machine for which every run is complete and nonoscillating. For the indexed $1'$-machines of Lemma 5.5, Finkel uses Cohen and Gold’s acceptance conversion and their effective normalization of runs before applying the row-by-row simulation. Separate that simulation from the injective index construction.

## Sources

- Olivier Finkel, “Highly Undecidable Problems about Recognizability by Tiling Systems,” *Fundamenta Informaticae* 91(2), 305–323 (2009), [doi:10.3233/FI-2009-0045](https://doi.org/10.3233/FI-2009-0045). Definitions 5.1–5.3, the paragraph following Definition 5.3, and Lemmas 5.4–5.5 in [arXiv:0811.3704v1](https://arxiv.org/abs/0811.3704v1).
