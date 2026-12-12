# Stochastic integration of bounded predictable processes

Fix a finite horizon and let $S$ be a semimartingale. The elementary stochastic integral $H\mapsto H\mathbin\bullet S$ on bounded simple predictable processes extends uniquely to a continuous linear map from bounded predictable processes, with the uniform norm, to semimartingales with the [Émery topology](emery-topology-on-semimartingales.md).

The extension satisfies bounded dominated convergence: if $H_n$ are bounded predictable processes, uniformly bounded by one, and $H_n\to0$ pointwise, then $H_n\mathbin\bullet S\to0$ in the Émery topology.

## Depends on

- [Semimartingale](../../stochastic-calculus/it-s-formula/semimartingales-with-jumps/semimartingale.md)
- [The Émery topology on semimartingales](emery-topology-on-semimartingales.md)

## Proof depends on

None.

## Sources

- J. Teichmann, [*Mathematical Finance*](https://metaphor.ethz.ch/x/2019/hs/401-4889-00L/src/lecturenotesMF20180108.pdf), ETH Zürich lecture notes, Chapter 1, §1: Theorem 1.25 and the semimartingale extension immediately after Theorem 1.26.
- R. L. Karandikar, [“Remarks on the stochastic integral”](https://insa.nic.in/writereaddata/UpLoadedFiles/IJPAM/Vol48_2017_4_ART02.pdf), *Indian Journal of Pure and Applied Mathematics* 48 (2017), 469–493: Remark 2.5 and Theorem 3.1.
