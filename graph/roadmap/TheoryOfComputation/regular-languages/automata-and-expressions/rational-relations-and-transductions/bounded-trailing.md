# Bounded trailing of a transducer

Let $T$ be a nondeterministic finite transducer reading one input letter per step, with initial state $q_0$, state set $Q$, accepting states $F$, input alphabet $\Sigma$ and output alphabet $\Gamma$. Write $p\xrightarrow{x/y}q$ for a run segment that reads $x$, produces $y$ and goes from $p$ to $q$.

The transducer has *bounded trailing* if there is a single $t\in\mathbb N$ with the following property. For all $q_1,q_2\in Q$, $f_1,f_2\in F$, input words $a,b_1,b_2\in\Sigma^*$ and output words $u,v,w_1,w_2\in\Gamma^*$, if both runs exist,

$$
\begin{aligned}
q_0 &\xrightarrow{a/uv} q_1 \xrightarrow{b_1/w_1} f_1,\\
q_0 &\xrightarrow{a/u} q_2 \xrightarrow{b_2/vw_2} f_2,
\end{aligned}
$$

then $|v|\le t$. After the common input prefix $a$, the first run has already produced $v$ beyond $u$; the second produces that same $v$ at the start of its remaining output. Only the prefix $a$ is shared: the accepting continuations may read different words $b_1$ and $b_2$. The definition does not assume finite-valuedness.

## Depends on

- [Finite-valued nondeterministic transducers](finite-valued-nondeterministic-transducers.md) (the underlying transducer and its runs)

## Sources

- E. Burjons, F. Frei and M. Raszyk, “From Finite-Valued Nondeterministic Transducers to Deterministic Two-Tape Automata,” [LICS 2021](https://doi.org/10.1109/LICS52264.2021.9470688). [arXiv:2005.13710v3](https://arxiv.org/abs/2005.13710v3), Section III, Definition 11.
