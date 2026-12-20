# Hadamard products of integer rational word series are rational

Let $\Sigma$ be a finite alphabet and let $S,T\colon\Sigma^*\to\mathbb Z$ be rational formal series on the words in $\Sigma$. Their Hadamard product is again a rational series over $\mathbb Z$. Its coefficient at every word $w\in\Sigma^*$ is

$$
(S\odot T)(w)=S(w)\,T(w).
$$

## Depends on

- [Formal power series on a free monoid and their Hadamard product](../../regular-languages/automata-and-expressions/weighted-automata-and-rational-series/semirings-and-formal-power-series.md)
- [Rational series](../../regular-languages/automata-and-expressions/weighted-automata-and-rational-series/rational-series.md)

## Proof depends on

- [Kleene–Schützenberger theorem for rational and recognizable series](../../regular-languages/automata-and-expressions/weighted-automata-and-rational-series/kleene-schutzenberger-theorem.md)
- [Weighted automata over a semiring](../../regular-languages/automata-and-expressions/weighted-automata-and-rational-series/weighted-automata-over-a-semiring.md)

## Proof idea

In the product construction of Droste and Kuske, the states are pairs of states of the two automata. Initial weights, transition weights for the same letter, and final weights are multiplied componentwise. Because integer weights commute, the behavior of this automaton at each word is the product of the two behaviors there.

## Sources

- P. Bell, V. Halava, T. Harju, J. Karhumäki and I. Potapov, [*Matrix equations and Hilbert's tenth problem*](https://doi.org/10.1142/S0218196708004925), International Journal of Algebra and Computation 18 (2008), 1231–1241; [authors' technical report](https://users.utu.fi/harju/articles/MatrixEquations.pdf), §2.2 (Schützenberger's closure result) and §4 (its application over the integers).
- M. Droste and D. Kuske, [*Weighted automata*](https://eiche.theoinf.tu-ilmenau.de/kuske/Publications/DroK21.pdf), in J.-É. Pin (ed.), *Handbook of Automata Theory*, vol. I, EMS Press, 2021, Chapter 4, Lemma 4.3 and its proof (product construction for commuting coefficient semirings), and Theorem 4.8 (recognizable and rational series coincide).
