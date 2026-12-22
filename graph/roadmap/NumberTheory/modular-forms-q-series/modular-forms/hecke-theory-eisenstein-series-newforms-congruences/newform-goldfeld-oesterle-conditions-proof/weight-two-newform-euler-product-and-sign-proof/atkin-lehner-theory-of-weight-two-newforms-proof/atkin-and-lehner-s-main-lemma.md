# Atkin and Lehner's main lemma

Let $N \ge 1$, $k \in \mathbb{Z}$ and $f = \sum_{n \ge 1} a_n q^n \in S_k(\Gamma_0(N))$, and suppose
$a_n = 0$ for every $n$ coprime to $N$. Then, for each prime $p \mid N$, there is
$g_p \in S_k(\Gamma_0(N/p))$ with

$$f = \sum_{p \mid N \text{ prime}} g_p \mid_k \begin{pmatrix} p & 0 \\ 0 & 1 \end{pmatrix}.$$

In particular, $f$ is old.

Carlton's proof (§2, proof of Theorem 1) runs as follows.

1. $f \mid \operatorname{diag}(N^{-1}, 1)$ lies in $S_k(\Gamma^0(N))$, where
   $\Gamma^0(N) = \{b \equiv 0 \bmod N\}$, and has the same coefficients in $q_N = e^{2\pi i z/N}$.
2. On $S_k(\Gamma(N))$, which carries an action of $\mathrm{SL}_2(\mathbb{Z}/N)$, the projection
   $\pi_d(f) = \frac{1}{d}\sum_{b=0}^{d-1} f \mid \begin{pmatrix} 1 & bN/d \\ 0 & 1 \end{pmatrix}$ keeps
   exactly the coefficients with $d \mid n$ (Corato, Lemma 4.1).
3. By inclusion–exclusion, the hypothesis says that $f$ is in the kernel of
   $\pi = \prod_{p \mid N} (1 - \pi_p)$.
4. On an irreducible constituent $V = \bigotimes_i V_i$ of $\mathrm{SL}_2(\mathbb{Z}/N) = \prod_i
   \mathrm{SL}_2(\mathbb{Z}/p_i^{n_i})$, Carlton's Lemmas 2 and 3 identify the forms in $\ker \pi$ that are
   invariant under the image of $\Gamma^0(N)$ with the sum of the invariants under
   $\{b \equiv 0 \bmod N/p_i\}$, that is with $\sum_i S_k(\Gamma^0(N/p_i)) \cap V$. Corato's Lemma 4.4 and
   Theorem 4.6 give the same step for $\Gamma_1(N)$.
5. Undoing the conjugation of step 1 gives the statement. The cusp-form case is the same as the
   modular-form case (Carlton).

## Depends on

- [q-expansion coefficients](../../../../modular-group-slash-action-and-q-expansions/fourier-expansions-of-modular-forms/q-coeff.md), for the $a_n$
- [Level-raising map g ↦ g(dτ)](../../../oldforms-and-level-raising/rescale-lin.md), for $g_p \mid_k \operatorname{diag}(p, 1)$

## Proof depends on

- [Old Submodule Gamma0](../../../oldforms-and-level-raising/old-submodule-gamma0.md), for "in particular"

## Sources

- D. Carlton, *On a Result of Atkin and Lehner*, arXiv:math/9903131, §2, Theorem 1 and its proof,
  Lemmas 2 and 3, https://arxiv.org/abs/math/9903131
- M. Corato Zanarella, *Atkin-Lehner Theory* (2018), Theorem 3.3 and §4 (Lemmas 4.1, 4.3 and 4.4,
  Theorem 4.6), for $\Gamma_1(N)$, https://murilocorato.github.io/pdfs/Junior_Seminar_Paper.pdf
- W. Stein, *Newforms and Euler Products*, Math 252 lecture notes, 11/10/2003, Theorem 11.1.9 (statement),
  https://wstein.org/edu/Fall2003/252/lectures/11-10-03/11-10-03.pdf
