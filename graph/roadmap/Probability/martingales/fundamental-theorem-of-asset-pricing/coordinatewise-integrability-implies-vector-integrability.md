# Coordinatewise integrability implies vector integrability

Let $X=(X^1,\ldots,X^d)$ be real-valued semimartingales and let $h=(h^1,\ldots,h^d)$ be a predictable vector process. If

$$h^j\in L(X^j)\qquad(1\le j\le d),$$

then $h\in L_v(X^1,\ldots,X^d)$ and its vector stochastic integral is the sum of its scalar coordinate integrals:

$$\int_0^t\langle h_s,dX_s\rangle
=\sum_{j=1}^d\int_0^t h^j_s\,dX^j_s.$$

Thus coordinatewise scalar integrability is a sufficient condition for vector integrability; the two notions are not identified by definition.

## Depends on

- [Integrability of a predictable process against a semimartingale](semimartingale-integrable-predictable-process.md)
- [Integrability of a predictable vector process against semimartingales](vector-semimartingale-integrability.md)
- [Vector stochastic integral against semimartingales](vector-stochastic-integral.md)

## Proof depends on

None.

## Sources

- R. L. Karandikar, [“Remarks on the stochastic integral”](https://insa.nic.in/writereaddata/UpLoadedFiles/IJPAM/Vol48_2017_4_ART02.pdf), *Indian Journal of Pure and Applied Mathematics* 48 (2017), 469–493, §5, Remark 5.2.
