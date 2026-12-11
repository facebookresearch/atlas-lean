# Simulation on padded words with controlled errors

Given a nondeterministic real-time Büchi one-counter automaton $\mathcal A$ over a finite alphabet $\Sigma$, whose counter can test for zero, one can construct a real-time Büchi four-blind-counter automaton $\mathcal B$ over $\Gamma=\Sigma\cup\{A,B,0\}$ (three fresh letters) such that

$$
h^{-1}(L(\mathcal B))=L(\mathcal A),\qquad L(\mathcal B)\setminus h(\Sigma^\omega)\subseteq\mathcal L.
$$

Here $h$ pads the $i$th input letter with an alternating marker and $i$ zeros; $\mathcal L$ is the fixed padding-error language. Both conclusions concern the **same** constructed simulator.

## Expansion

In the construction of Lemma 4.2 the simulator splits each zero block as $u_iv_i$. The length of $u_i$ represents the simulated counter before the $i$th input letter. Finite control records whether $u_i$ is empty. Two pairs of blind counters alternate: on a correctly padded word one pair is exhausted while the other stores the new split. Lemma 4.3 analyzes the first incorrectly sized block in a word the simulator accepts. If it is not the initial block, it is shorter than its required length. These are the two error cases used in Lemma 4.5.

A further expansion should separate the transition construction, the alternating-pair invariant on correctly padded blocks, and the first-defect bound on accepted words outside the code image.

## Depends on

- [Real-time Büchi one-counter automata](../omega-languages-of-one-counter-automata/real-time-buchi-one-counter-automata.md)
- [Real-time Büchi automata with blind counters](real-time-buchi-blind-counter-automata.md)
- [Alternating padding code for infinite words](alternating-padding-code.md)
- [The padding-error language](padding-error-language.md)

## Proof depends on

None.

## Sources

- O. Finkel and M. Skrzypczak, “On the Expressive Power of Non-deterministic and Unambiguous Petri Nets over Infinite Words,” *Fundamenta Informaticae* 183(3–4), 243–291 (2021), [journal](https://doi.org/10.3233/FI-2021-2088), [arXiv:2107.04025v2](https://arxiv.org/abs/2107.04025v2), Lemmas 4.2 and 4.3, and their joint use in the proof of Lemma 4.5.
