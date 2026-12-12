# Acceptance in the matrix model of a measure-once quantum automaton

Over a finite alphabet $\Sigma$, an $n$-state measure-once quantum automaton is a triple
$\mathcal Q=(P,\{X_a:a\in\Sigma\},u)$. Here $P$ is an orthogonal projection on $\mathbb C^n$,
each $X_a$ is a unitary $n\times n$ matrix, and $u\in\mathbb C^n$ is a unit column vector.
For a word $w=a_1\cdots a_t\in\Sigma^*$ its acceptance probability is

$$
\mathcal Q(w)=\lVert P X_{a_t}\cdots X_{a_1}u\rVert_2^2.
$$

The first letter acts first. For the empty word the matrix product is the identity.

## Depends on

- [Orthogonal projection](../../../../QuantumInformation/quantum-foundations/gleason-s-theorem/is-orth-proj.md)

## Sources

- P. C. Bell and M. Hirvensalo, [“On injectivity of quantum finite automata”](https://doi.org/10.1016/j.jcss.2021.05.002), *J. Comput. System Sci.* 122 (2021), 19–33. [Author version](https://arxiv.org/abs/1907.01471v2), §2 (words and reversal), §3, Definition 1.
