# Constructing a counter machine for the reversed language

Give the effective machine transformation used in the reduction from
suffix-density to prefix-density. For fixed nonnegative integers $k$ and
$\ell$, the input is a nondeterministic one-way $k$-counter machine $M$ over
a finite alphabet $\Sigma$. On every accepting computation, each counter
switches between increasing and decreasing at most $\ell$ times. The required
output is a machine with the same bounds and alphabet that accepts exactly
$\{w^R:w\in L(M)\}$, where $L(M)$ is the language accepted by $M$ and
$w^R$ is $w$ read in reverse order.

An expansion should specify the transformation on finite machine descriptions,
relate acceptance by the output to acceptance of the reversed word by the
input machine, and account for the counter and reversal bounds. The
prefix-density reduction needs the instance $k=\ell=1$.

## Depends on

- [Reversal-bounded counter machines](reversal-bounded-counter-machines.md)

## Proof depends on

None.

## Sources

- J. Eremondi, O. H. Ibarra and I. McQuillan, [“On the Density of Context-Free and Counter Languages”](https://doi.org/10.1142/S0129054118400051), *International Journal of Foundations of Computer Science* 29(2), 233–250 (2018). [arXiv:1903.03001v1](https://arxiv.org/abs/1903.03001v1), §2 (machine model and reversal bounds) and §3, proof of Corollary 4, first sentence (closure under reversal for each fixed pair of bounds).
