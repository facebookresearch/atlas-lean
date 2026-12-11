# Shortening trail blocks gives distinct outputs on one input

In the output-head-first case of Burjons, Frei and Raszyk's necessity proof, shortening successive blocks of a trail yields more outputs **on the same input**, not just more accepting runs. The following is the induction invariant of Claim 16.

Let $T$ be a nondeterministic finite transducer with input alphabet $\Sigma$, output alphabet $\Gamma$ and state set $Q_T$. Let $A$ be a deterministic two-tape automaton with state set $Q_A$ recognizing $L(T)$, normalized so that exactly one head moves per step. Fix $k\ge 1$ (the output bound in the application). Write $s$ for the maximum number of letters emitted on one transition and $g$ for the maximum, over states from which acceptance is reachable, of the shortest input length to an accepting state. Define block lengths by

$$
\begin{aligned}
h &=(g+1)(|Q_A|+1), & t_0 &= h+(g+1)s,\\
t_j &= 2s+s\Bigl(1+j\sum_{\ell=0}^{j-1}t_\ell\Bigr)\bigl(1+|Q_T|\,|Q_A|^j\bigr) && (1\le j\le k).
\end{aligned}
$$

Take two accepting runs witnessing a trail $v$: on the same input prefix $a$ one run produces $uv$, while the other produces $u$, reaches a state $q$, and then produces $vw$ on an accepting continuation ending in $f$. Suppose $|v|>h+\sum_{j=1}^k t_j$. Write $v=P v_k\cdots v_1 H$ with $|H|=h$ and $|v_j|=t_j$. Use the second run with its continuation shortened after producing $v$, as in the proof, so that $|w|<(g+1)s$. On this second accepted pair suppose $A$ finishes reading $v_1$ on the output tape before it finishes reading $a$ on the input tape.

For **each** $0\le i\le k$ there exist a continuation $b\in\Sigma^*$ and words $z_j\in\Gamma^*$ with $|z_j|<|v_j|$ for $1\le j\le i$. Set $U_i=uP v_k\cdots v_{i+1}$, with an empty block range denoting the empty word. The witnesses have both properties:

1. The second run of $T$ on $a$, ending in $q$ with output $u$, can be continued on $b$ to the same accepting state $f$. Its **whole** output is $U_i z_i\cdots z_1 H w$.
2. On the single input $ab$, $A$ accepts each of the following outputs, one for every $0\le r\le i$:

    $$
    U_i\,v_i\cdots v_{r+1}\,z_r\cdots z_1\,H w.
    $$

    All these runs share the original initial computation through the cut after $U_i$ on the output tape: at that cut the input head has read the same prefix of $a$ and the automaton is in the same state. The cut is taken in the original run's factorization at the block boundaries.

Each successive output is strictly shorter because $z_r$ replaces $v_r$. At $i=0$ there is just the original output; at $i=k$ there are $k+1$ pairwise distinct outputs for one input, contradicting $k$-valuedness when $k$ is a bound for $T$.

## Depends on

- [Finite-valued nondeterministic transducers](finite-valued-nondeterministic-transducers.md)
- [Bounded trailing of a transducer](bounded-trailing.md)
- [Deterministic two-tape finite automata](deterministic-two-tape-finite-automata.md)

## Sources

- E. Burjons, F. Frei and M. Raszyk, “From Finite-Valued Nondeterministic Transducers to Deterministic Two-Tape Automata,” [LICS 2021](https://doi.org/10.1109/LICS52264.2021.9470688). [arXiv:2005.13710v3](https://arxiv.org/abs/2005.13710v3), Section II, Definitions 5–6 (shortcut guarantee and output speed); Section V, the block lengths and output-head-first case in the proof of Theorem 15, Claim 16, its $i=k$ instantiation and its induction proof.
