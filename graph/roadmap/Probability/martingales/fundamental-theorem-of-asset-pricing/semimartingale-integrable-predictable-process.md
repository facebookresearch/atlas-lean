# Integrability of a predictable process against a semimartingale

Let $S$ be a real-valued semimartingale and $H$ a real-valued predictable process. Put

$$H^{(n)}=H\mathbf 1_{\{|H|\le n\}}.$$

The process $H$ is *integrable with respect to $S$*, written $H\in L(S)$, when the bounded stochastic integrals $H^{(n)}\mathbin\bullet S$ form a Cauchy sequence in the [Émery topology](emery-topology-on-semimartingales.md). In that case,

$$H\mathbin\bullet S=\lim_{n\to\infty} H^{(n)}\mathbin\bullet S.$$

## Depends on

- [Stochastic integration of bounded predictable processes](bounded-predictable-stochastic-integral.md)
- [The Émery topology on semimartingales](emery-topology-on-semimartingales.md)

## Proof depends on

None.

## Sources

- J. Teichmann, [*Mathematical Finance*](https://metaphor.ethz.ch/x/2019/hs/401-4889-00L/src/lecturenotesMF20180108.pdf), ETH Zürich lecture notes, Chapter 1, §1, Definition 1.27.
- R. L. Karandikar, [“Remarks on the stochastic integral”](https://insa.nic.in/writereaddata/UpLoadedFiles/IJPAM/Vol48_2017_4_ART02.pdf), *Indian Journal of Pure and Applied Mathematics* 48 (2017), 469–493, §§2–4, especially Theorem 4.4.
