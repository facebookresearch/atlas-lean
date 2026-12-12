# The one-dimension-higher lift of an effective subshift is sofic

Let $X\subseteq\Sigma^{\mathbb Z^d}$ be an effective subshift over a finite alphabet $\Sigma$. Its lift to $\mathbb Z^{d+1}$ consists of the configurations obtained by repeating a configuration of $X$ unchanged along the additional coordinate:

$$
X^\uparrow=\{y\in\Sigma^{\mathbb Z^{d+1}}:\exists x\in X,\ \forall i\in\mathbb Z^d,\ \forall j\in\mathbb Z,\ y_{i,j}=x_i\}.
$$

This lift is a sofic subshift.

## Depends on

- [Subshifts of finite type, sofic and effective subshifts](subshifts-and-the-aperiodic-domino-problem.md)

## Proof depends on

None.

## Expansion

Start with a machine enumerating the forbidden patterns of $X$. Give the finite local rules of the simulation and the letter map that retains the visible layer, uniformly from that machine. The image must be the whole lift $X^\uparrow$.

## Sources

- Antonin Callard and Benjamin Hellouin de Menibus, [*The Aperiodic Domino Problem in Higher Dimension*](https://doi.org/10.4230/LIPIcs.STACS.2022.19), STACS 2022, §2.1, definition of a lift and Theorem 4, p. 19:3; attributed there to Durand, Romashchenko and Shen and to Aubrun and Sablik.
- Nathalie Aubrun and Mathieu Sablik, [*Simulation of Effective Subshifts by Two-dimensional Subshifts of Finite Type*](https://doi.org/10.1007/s10440-013-9808-5), *Acta Applicandae Mathematicae* 126 (2013), 35–63. See [the authors' version](https://arxiv.org/abs/1602.06095v1), Theorem 3.1 and §§3.4, 3.6–3.7: the local rules incorporate the enumerating machine, and the letter projection keeps the aligned layer.
