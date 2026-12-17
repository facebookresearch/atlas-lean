# Covariance of parity estimates made from the same labeled examples

For an arbitrary sign labeling of the $n$-bit cube, use one batch of $m>0$ independent
uniformly drawn inputs. Estimate each Fourier coefficient by averaging the label times
its coordinate parity on those inputs. For any coordinate sets $S,T$, the mean product
of the two estimation errors is $(\mathbf1_{S=T}-\hat f(S)\hat f(T))/m$. In particular,
sharing examples does not make distinct estimates independent in general.

## Sources

- R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1), May 2021 edition, Proposition 3.30, p. 80, analyzes estimation of a single parity coefficient. Exercise 3.41(a), p. 90, asks for reuse of one sample in the learner of Theorem 3.29. The joint covariance identity for estimates from that sample is proved here.
