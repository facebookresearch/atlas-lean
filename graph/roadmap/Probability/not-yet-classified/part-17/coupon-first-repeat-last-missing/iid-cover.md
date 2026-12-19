# Same-stream cover event

Let $X_0,X_1,\ldots$ be labels and $\mu$ a measure under which
the first $t$ draws $X_0,\ldots,X_{t-1}$ are independent, a.e.-measurable and uniform on $n$
labels; by `iIndepFun.isProbabilityMeasure`, $\mu$ is then a probability measure. The
probability that the first $\min(k,t)$ draws are pairwise distinct and `collectionTime X ≤ t` is
`joint n k t 0`.

## Sources

- derived here from `CouponCollector.collectionTime` and the uniform word law.
