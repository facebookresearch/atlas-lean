# Vector stochastic integral against semimartingales

Let $X=(X^1,\ldots,X^d)$ be real-valued semimartingales and let $h=(h^1,\ldots,h^d)\in L_v(X^1,\ldots,X^d)$. With

$$Y^h=\sum_{j=1}^d \left(\frac{h^j}{|h|}\mathbf 1_{\{|h|\ne0\}}\right)\mathbin\bullet X^j,$$

the *vector stochastic integral* of $h$ against $X$ is

$$\int_0^t\langle h_s,dX_s\rangle
=\int_0^t |h_s|\,dY^h_s.$$

The right-hand side is defined because the scalar characterization of vector integrability gives $|h|\in L(Y^h)$. This construction agrees with the vector stochastic integral obtained by extending the elementary integral from simple vector integrands.

## Depends on

- [Scalar characterization of vector semimartingale integrability](scalar-characterization-of-vector-integrability.md)
- [Integrability of a predictable process against a semimartingale](semimartingale-integrable-predictable-process.md)

## Proof depends on

None.

## Sources

- R. L. Karandikar, [“Remarks on the stochastic integral”](https://insa.nic.in/writereaddata/UpLoadedFiles/IJPAM/Vol48_2017_4_ART02.pdf), *Indian Journal of Pure and Applied Mathematics* 48 (2017), 469–493, §5, the definition immediately after Lemma 5.1.
