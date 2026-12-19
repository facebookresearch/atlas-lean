# Reading Hamming weight from minimum leaf size

Fix $d\ge 2$, and write a minimum AND-rooted depth-$d$ formula for a nonconstant Boolean function as $\varphi=\bigwedge_{i=1}^{t}\varphi_i$. Let $1\le n\le t$, let $p>n$ be prime, and suppose that for some integers $k\ge 0$ and $1\le r<p$ the first $n$ child sizes are all divisible by $p^k$ with $|\varphi_i|/p^k\equiv r\pmod p$.

For a nonzero string $x\in\{0,1\}^{n}$, let $f_x$ be the conjunction of those children $\varphi_i$ for which $x_i=1$. Suppose $f_x$ is nonconstant. Then $p^k$ divides the minimum AND-rooted leaf size $L_d^{\wedge}(f_x)$, and

$$
\frac{L_d^{\wedge}(f_x)}{p^k}\equiv r\,\mathrm{wt}(x)\pmod p.
$$

Since $r$ is invertible modulo $p$ and $\mathrm{wt}(x)\le n<p$, the residue determines the weight itself.

## Depends on

- [Minimum leaf size with a prescribed output gate](formula-leaf-size.md)
- [Hamming weight](../../../../../Analysis/harmonic-analysis/discrete-fourier-analysis/symmetrization-and-the-approximate-degree-of-par/hamming-weight.md)

## Proof depends on

- [Exact leaf size for a selected subconjunction](optimal-subconjunctions.md)

## Sources

- Rahul Ilango, [*Approaching MCSP from Above and Below*](https://doi.org/10.4230/LIPIcs.ITCS.2020.34), ITCS 2020, §1.4, p. 34:10 (displayed dot product and modular inverse), and the congruence in the proof of Proposition 4.7, p. 34:19.
