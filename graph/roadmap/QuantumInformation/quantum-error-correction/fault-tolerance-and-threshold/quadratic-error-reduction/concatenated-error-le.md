# Error recursion for concatenated fault-tolerant codes

Let $c>0$ be real and $(p_j)_{j\ge 0}$ a sequence of nonnegative real numbers. Suppose
$p_{j+1}\le c p_j^2$ for every integer $j\ge 0$. Then for every integer $k\ge 0$,

$$
p_k\le \frac{(c p_0)^{2^k}}{c}.
$$

In a concatenated code, $p_j$ can bound the failure probability of a level-$j$ gadget.
The inequality for one level is a hypothesis here, not a conclusion about the gadgets.

For a target error, see the [sufficient depth](concatenated-error-le-of-depth.md) and
[its asymptotic growth](concatenated-error-depth-is-big-o.md). The cases of
[zero initial error](concatenated-error-eq-zero.md) and a
[large target](concatenated-error-initial-le.md) require no logarithms.

## Sources

- R. de Wolf, *Quantum Computing: Lecture Notes*, arXiv:1907.09415v6, §21.6 (not read; unverified). <https://arxiv.org/pdf/1907.09415v6>
