# Rank–trace inequality with multiplicities

Let $n$ and $J$ be finite index sets, let $v_j\in\mathbb C^n$ for $j\in J$ be vectors with real weights $m_j\ge0$, and put $P=\sum_{j\in J}m_jv_jv_j^*$. Let $Q$ be a Hermitian $n\times n$ matrix with at most $b$ strictly positive eigenvalues, counted with multiplicity. For $c>0$ write $g_c(x)=x^2-cx-(\max\{x-c,0\})^2$ for $x\ge0$. Then

$$
c\operatorname{tr}P+\sum_{j\in J}g_c\bigl(m_j\|v_j\|^2\bigr)+2c\operatorname{tr}Q-c^2b\le\|P+Q\|_F^2,
$$

where $\|v_j\|$ is the Euclidean norm, $\|A\|_F^2=\sum_{i,k}|A_{ik}|^2$ is the squared Frobenius norm, and both traces are real.

## Proof depends on

- [Spectral theorem for Hermitian matrices](../../../../../LinearAlgebra/eigenvalues-and-canonical-forms/canonical-and-normal-forms-of-matrices/spectral-theorem-for-hermitian-matrices.md)

## Sources

- Anthropic, *formal-math*, commit `11b6c7e3c927df2658f513b6b68ea7f8929c62c5`, `zeta23/Zeta23/ZeroSide/RankTraceMult.lean`, lines 275–286 (not read; unverified).

The inequality as stated is derived here.
