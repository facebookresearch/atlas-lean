# Borodin–Cook–Dymond–Ruzzo–Tompa theorem: LogCFL is closed under complementation

The class $\mathsf{LogCFL}$ of languages logspace many-one reducible to context-free languages is closed under complementation.

**Theorem (Borodin, Cook, Dymond, Ruzzo, and Tompa, 1989).**

$$
\mathsf{LogCFL} = \mathsf{coLogCFL}.
$$

Via the characterizations of Sudborough (1978) and Venkateswaran (1991) identifying $\mathsf{LogCFL}$ with $\mathsf{NAuxPDA}(\log n, n^{O(1)})$ and logspace-uniform $\mathsf{SAC}^1$ (polynomial-size logarithmic-depth circuits with unbounded fan-in OR gates and fan-in-2 AND gates), the same result establishes $\mathsf{SAC}^1 = \mathsf{coSAC}^1$.

## Depends on

- [Polynomial time on multi-tape machines](../time-and-space-classes-on-multi-tape-machines/p.md)
- [Chomsky normal form](../../context-free-languages/grammars-and-pushdown-automata/chomsky-normal-form/is-chomsky-normal-form.md)

## Proof depends on

- [Immerman-Szelepcsenyi theorem: NL = coNL](../immerman-szelepcsenyi.md)

## Expansion

Formalize $\mathsf{LogCFL}$ via logspace-reducible context-free languages and prove its equivalence with both $\mathsf{SAC}^1$ (logspace-uniform polynomial-size $O(\log n)$-depth circuits with unbounded fan-in OR gates and fan-in-2 AND gates) and $\mathsf{NAuxPDA}(\log n, n^{O(1)})$ (Sudborough 1978, Venkateswaran 1991). Adapt the Immerman–Szelepcsényi inductive counting method to semi-unbounded circuits / surface-configuration trees to compute exact gate-evaluation counts level by level inside $\mathsf{SAC}^1$, establishing $\mathsf{SAC}^1 = \mathsf{coSAC}^1$.

## Sources

- A. Borodin, S. A. Cook, P. W. Dymond, W. L. Ruzzo, and M. Tompa, "Two applications of inductive counting for complementation problems", *SIAM Journal on Computing* 18(3) (1989), 559–578.
- I. H. Sudborough, "On the tape complexity of deterministic context-free languages", *Journal of the ACM* 25(3) (1978), 405–414.
- H. Venkateswaran, "Properties that characterize LOGCFL", *Journal of Computer and System Sciences* 43(2) (1991), 380–404.
