# Long-range order of O(n) spins with couplings bounded below

Let $d \ge 3$ and $n \ge 1$. For an even integer $L \ge 4$ let $T_L = (\mathbb{Z} / L \mathbb{Z})^d$ and let $E_L$ be the set of pairs of
nearest neighbours in $T_L$. For couplings $K = (K_e)_{e \in E_L}$ with $K_e \ge 0$ let $\mathbb{E}_{L, n, K}$ be the expectation under the
probability measure on $(\mathbb{S}^{n-1})^{T_L}$ whose density with respect to the uniform product measure is proportional to

$$
\exp\Bigl(\sum_{\{x, y\} \in E_L} K_{\{x, y\}} \langle \sigma_x, \sigma_y \rangle\Bigr) .
$$

For $n = 1$ this is the Ising model and for $n = 3$ the classical Heisenberg model. The statement considered here is: there are
$\kappa < \infty$ and $c > 0$, which depend only on $d$ and $n$, such that

$$
\frac{1}{|T_L|^2} \sum_{x, y \in T_L} \mathbb{E}_{L, n, K} \langle \sigma_x, \sigma_y \rangle \ge c
$$

for every even $L \ge 4$ and all couplings with $K_e \ge \kappa$ for every $e \in E_L$. The couplings need not be invariant under
translations, and no upper bound on them is assumed.

## Depends on

- [Fröhlich–Simon–Spencer infrared bound and long-range order in d >= 3](frohlich-simon-spencer-infrared-bound.md), for the
  model on the torus with equal couplings; here the couplings depend on the edge

## Proof depends on

None.

## Remarks

The source's claims beyond the statement above. Lieb asks, in Problem C of his note, for a robust proof of the known cases of long-range order with a
continuous symmetry, one that still works when the couplings vary from edge to edge; he contrasts the infrared bounds, whose proofs rely on couplings that are the same for all
translates of an edge, with the Peierls argument, for which lower bounds on the couplings are enough (not read; unverified).
Garban and Spencer point out, in Remark 14(2) of their article, that for $n \ge 3$ long-range order was not known for couplings that vary in space and are bounded
below, for lack of a correlation inequality (not read; unverified). In Section 1.1 they name a series of papers by Balaban as a robust technique for breaking of the
$O(n)$ symmetry (not read; unverified).

## Expansion

- Check the statement against Problem C of Lieb's note and against Remark 14(2) of Garban and Spencer.
- Prove or refute the statement for $n \ge 3$.
- Add the form for free boundary conditions on boxes, and the one for symmetry breaking in infinite volume.

## Related topics

- [Fröhlich–Simon–Spencer infrared bound and long-range order in d >= 3](frohlich-simon-spencer-infrared-bound.md): the case of equal couplings

## Sources

- E. H. Lieb, "Long range order for the quantum Heisenberg model", contributed January 27, 1999, in the collection of open problems in
  mathematical physics, Problem C, <https://web.math.princeton.edu/~aizenman/OpenProblems_MathPhys/9901.HeisenbergFerr.html> (not
  read; unverified). The precise form of the statement is defined here.
- C. Garban and T. Spencer, "Continuous symmetry breaking along the Nishimori line", *Journal of Mathematical Physics* 63(9) (2022),
  093302, <https://doi.org/10.1063/5.0087024>, Section 1.1, pp. 1–2, and Remark 14(2), p. 19, in the numbering of arXiv:2109.01617v3 (not
  read; unverified).
