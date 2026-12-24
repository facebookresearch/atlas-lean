# Borodin–Cook–Dymond–Ruzzo–Tompa theorem: $\mathsf{LogCFL}$ is closed under complementation

The class $\mathsf{LogCFL}$ of languages logspace many-one reducible to context-free languages is closed under complementation.

**Theorem (Borodin, Cook, Dymond, Ruzzo, and Tompa, 1989).** Let $\mathsf{LogCFL}$ be the class of languages logspace many-one reducible to a context-free language (languages over any finite alphabet, encoded in binary). Then

$$
\mathsf{LogCFL} = \mathsf{coLogCFL}.
$$

## Depends on

- [Log-space many-one reductions](../time-and-space-complexity-classes/log-space-red.md)
- [Context-free languages](../../automata-and-formal-languages/context-free-grammars-and-parsing/context-free-grammars/context-free-languages.md)

## Proof depends on

None.

## Expansion

Add planned proof-prerequisite pages for the characterizations of $\mathsf{LogCFL}$ as $\mathsf{NAuxPDA}(\log n, n^{O(1)})$ (Sudborough, 1978) and as logspace-uniform $\mathsf{SAC}^1$ (Venkateswaran, 1991: polynomial-size, logarithmic-depth Boolean circuits with unbounded fan-in OR gates, fan-in-2 AND gates, and negations only at the inputs, i.e., literals $x_i$ and $\neg x_i$). Adapt the inductive counting technique (analogous to Immerman–Szelepcsényi, without invoking $\mathsf{NL} = \mathsf{coNL}$ as a black box) to semi-unbounded circuits / surface-configuration trees to compute exact counts of true gates layer by layer inside logspace-uniform $\mathsf{SAC}^1$, yielding $\mathsf{SAC}^1 = \mathsf{coSAC}^1$ and hence $\mathsf{LogCFL} = \mathsf{coLogCFL}$.

## Sources

- A. Borodin, S. A. Cook, P. W. Dymond, W. L. Ruzzo, and M. Tompa, "Two applications of inductive counting for complementation problems", *SIAM Journal on Computing* 18(3) (1989), 559–578, Corollary 15 (pp. 571–572).
- I. H. Sudborough, "On the tape complexity of deterministic context-free languages", *Journal of the ACM* 25(3) (1978), 405–414 (cited via Borodin et al., 1989; not read; unverified).
- H. Venkateswaran, "Properties that characterize LOGCFL", *Journal of Computer and System Sciences* 43(2) (1991), 380–404 (cited via Borodin et al., 1989; not read; unverified).
