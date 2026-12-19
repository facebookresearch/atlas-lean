# Undecidability of prefix-density for one-counter one-reversal machines

There is no algorithm that, given a nondeterministic one-way one-counter
machine $M$ over its finite input alphabet $\Sigma$, decides whether every
word in $\Sigma^*$ is a prefix of a word accepted by $M$. The input machines
are restricted to $\mathrm{NCM}(1,1)$: the counter starts at zero and, on each
accepting computation, it can no longer increase once it has decreased.
Writing $L(M)$ for the accepted language, the question is whether

$$
\forall u\in\Sigma^*\;\exists v\in\Sigma^*:\quad uv\in L(M).
$$

## Proof idea

Eremondi, Ibarra and McQuillan reduce suffix-density to prefix-density.
They invoke closure of $\mathrm{NCM}(k,\ell)$ under word reversal for each
fixed pair of bounds. With one counter and one reversal, a prefix-density
test applied to a machine for $L(M)^R$ would therefore decide suffix-density
of $L(M)$, contrary to Proposition 7: the reversed language is prefix-dense
exactly when the original language is suffix-dense.

## Depends on

- [Reversal-bounded counter machines](reversal-bounded-counter-machines.md)
- [Prefix-dense, suffix-dense and infix-dense languages](prefix-suffix-and-infix-dense-languages.md)
- [Decidability by multi-stack machines](../../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Suffix-density is undecidable for reversal-bounded counter languages](suffix-density-of-counter-languages.md) (the nondeterministic one-counter, one-reversal case).
- [Constructing a counter machine for the reversed language](reversing-a-reversal-bounded-counter-machine.md) (with the same one-counter, one-reversal bounds).
- [Word reversal exchanges suffix-density and prefix-density](prefix-density-under-word-reversal.md).

## Sources

- J. Eremondi, O. H. Ibarra and I. McQuillan, [“On the Density of Context-Free and Counter Languages”](https://doi.org/10.1142/S0129054118400051), *International Journal of Foundations of Computer Science* 29(2), 233–250 (2018). [arXiv:1903.03001v1](https://arxiv.org/abs/1903.03001v1), §2, Definitions 1–2 and the definition of $\mathrm{NCM}(k,\ell)$; §3, Proposition 7 and Corollary 4 with its proof.
