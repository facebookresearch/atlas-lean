# Linear-space translation of automaton nonemptiness to reachability

Let $A=(V,Q,\Delta,I,F)$ be a succinct alternating finite automaton. A configuration is a Boolean vector $s$ indexed by $Q$, encoding its active states. The initial vectors satisfy $I(s)$ and the target vectors satisfy $F(s)$. The direct Boolean transition system uses the transition relation

$$
T(s,s')=\exists b\in\{0,1\}^{V}\;\bigwedge_{q\in Q}\bigl(s_q\Rightarrow\Delta(q)(b,s')\bigr).
$$

Here $b$ is one letter shared by all active states, and $\Delta(q)(b,s')$ evaluates the transition formula on that letter and the next-state vector. The symbolic system is constructed in linear space. A target vector is reachable from an initial vector if and only if $A$ accepts a word; equivalently, the language of $A$ is empty if and only if no such vector is reachable. Reachability includes a path of length zero.

## Depends on

- [Succinct alternating finite transducers](succinct-alternating-finite-transducers.md)

## Proof depends on

None.

## Sources

- L. Holík, P. Janků, A. W. Lin, P. Rümmer and T. Vojnar, [“String constraints with concatenation and transducers solved efficiently”](https://doi.org/10.1145/3158092), *Proceedings of the ACM on Programming Languages* 2 (POPL), Article 4, 2018, [technical report](https://arxiv.org/abs/2010.15975v1), Lemma 4.3 and §8.1, direct translation (1) and Lemma 8.1.
