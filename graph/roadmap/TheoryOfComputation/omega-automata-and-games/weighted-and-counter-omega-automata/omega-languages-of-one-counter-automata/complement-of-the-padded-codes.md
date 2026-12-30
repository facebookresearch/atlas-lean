# Words that are not padded codes form a real-time one-counter ω-language

Let $\Omega=\{a,b,E,A,B,F,0\}$ and let $K\ge2$ be an integer. For $\sigma=\sigma_1\sigma_2\sigma_3\cdots\in\{a,b\}^\omega$ put $g(\sigma)=\sigma_1E^{20}\sigma_2E^{20^2}\sigma_3E^{20^3}\cdots$, so that the letter $\sigma_i$ is followed by $20^i$ letters $E$. For an infinite word $x=x_1x_2\cdots$ over $\{a,b,E\}$ put $h_K(x)=x_1\,0^K\,x_2\,0^{K^2}\,x_3\,0^{K^3}\cdots$. The *padded codes* are the words $h_K(g(\sigma))$ with $\sigma\in\{a,b\}^\omega$. The map $g$ is the one used in [Real-time Büchi counter automata for Σ¹₁ sets of infinite words](real-time-counter-automata-for-sigma-one-one-sets.md), and $h_K$ the one used in [One counter simulates several counters on padded words](several-counters-simulated-by-one-on-padded-words.md). The map $\sigma\mapsto h_K(g(\sigma))$ is injective.

The set of all words of $\Omega^\omega$ that are not padded codes is accepted by a [real-time Büchi one-counter automaton](real-time-buchi-one-counter-automata.md), which can be computed from $K$.

## Depends on

- [Real-time Büchi one-counter automata](real-time-buchi-one-counter-automata.md), also for Büchi automata with several counters.

## Expansion

A good expansion lists the finitely many ways in which a word can fail to be a padded code: a condition that a finite Büchi automaton can check, or two consecutive blocks whose lengths do not have the required ratio, which one counter can detect.

## Sources

- Olivier Finkel, "Highly Undecidable Problems For Infinite Computations", *RAIRO - Theoretical Informatics and Applications* 43(2), 2009, pp. 339–364, doi:[10.1051/ita/2009001](https://doi.org/10.1051/ita/2009001), in the numbering of arXiv:0901.0373v1, Lemmas 3.7 and 3.8 (not read; unverified), for the use of the complement of a set of codes. The statement is derived here.
