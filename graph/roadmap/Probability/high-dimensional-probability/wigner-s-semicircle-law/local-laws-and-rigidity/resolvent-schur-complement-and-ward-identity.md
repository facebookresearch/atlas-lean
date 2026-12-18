# Resolvent Schur complement formula and Ward identity

For any Hermitian $N \times N$ matrix $H$ and spectral parameter $z = E + i\eta \in \mathbb{C}_+$, the resolvent $G(z) = (H - zI)^{-1}$ satisfies the Schur complement formula for diagonal entries, rank-one minor removal identities, and the Ward identity $\sum_j |G_{ij}(z)|^2 = \eta^{-1} \operatorname{Im} G_{ii}(z)$.

Fix an integer $N \ge 2$, a Hermitian $N \times N$ matrix $H = (h_{ij})_{1 \le i, j \le N}$, and $z = E + i\eta \in \mathbb{C}_+$ (so $\eta = \operatorname{Im} z > 0$). Because $H$ has real spectrum, $H - zI$ is invertible, and its **resolvent** (or Green function) is $G(z) := (H - zI)^{-1}$. For any subset $T \subset \{1, \dots, N\}$ with $T \ne \{1, \dots, N\}$, let $H^{(T)}$ denote the $(N - |T|) \times (N - |T|)$ minor obtained by removing rows and columns indexed by $T$, and let $G^{(T)}(z) := (H^{(T)} - zI)^{-1}$, writing $G^{(i)}(z)$ for $T = \{i\}$. Then:

1. **Schur complement (diagonal) formula:** for every $1 \le i \le N$, the denominator $h_{ii} - z - \sum_{a, b \ne i} h_{ia} G_{ab}^{(i)}(z) h_{bi}$ has strictly negative imaginary part (in particular, is nonzero), and

    $$
    G_{ii}(z) = \left(h_{ii} - z - \sum_{a, b \ne i} h_{ia} G_{ab}^{(i)}(z) h_{bi}\right)^{-1}.
    $$

2. **Off-diagonal and minor-removal identities:** for all distinct $i, j, k \in \{1, \dots, N\}$,

    $$
    G_{ij}(z) = -G_{ii}(z) \sum_{a \ne i} h_{ia} G_{aj}^{(i)}(z) = -G_{jj}(z) \sum_{b \ne j} G_{ib}^{(j)}(z) h_{bj},
    $$

    and $G_{ij}(z) - G_{ij}^{(k)}(z) = G_{ik}(z) G_{kj}(z) / G_{kk}(z)$, where $G_{kk}(z) \ne 0$ since $\operatorname{Im} G_{kk}(z) > 0$.

3. **Ward identity:** for every $1 \le i \le N$ and every $z = E + i\eta \in \mathbb{C}_+$,

    $$
    \sum_{j=1}^N |G_{ij}(z)|^2 = \frac{\operatorname{Im} G_{ii}(z)}{\eta}.
    $$

## Depends on

- [Empirical spectral measure of a Hermitian matrix](../empirical-spectral-measure-herm.md)
- [Stieltjes transform of a probability measure](../spectral-laws-and-dyson-bm/stieltjes-transform-and-inversion.md)

## Proof depends on

- [Empirical spectral measure of a Hermitian matrix](../empirical-spectral-measure-herm.md)
- [Stieltjes transform of a probability measure](../spectral-laws-and-dyson-bm/stieltjes-transform-and-inversion.md)

## Sources

- L. Erdős and H.-T. Yau, *A Dynamical Approach to Random Matrix Theory*, Courant Lecture Notes in Mathematics 28, American Mathematical Society (2017), [AMS](https://doi.org/10.1090/cln/028).
- L. Erdős, A. Knowles, H.-T. Yau, and J. Yin, *The local semicircle law for a general class of random matrices*, Electron. J. Probab. 18 (2013), no. 59, 1–58, [DOI](https://doi.org/10.1214/EJP.v18-2473), Section 4, Lemma 4.5.
