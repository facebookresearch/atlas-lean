# Array of independent variables uniform on the unit interval

`IsUniformArray U μ` says
that every `U n j` is measurable, that the family `(U n j)` indexed by `(n, j) : ℕ × ℕ` is
independent under `μ`, and that each `U n j` has law `volume.restrict (Icc 0 1)`. The
independence already forces `μ` to be a probability measure (`iIndepFun.isProbabilityMeasure`),
so the results below take it from `hU` rather than as a separate instance.

## Sources

- P. Chigansky, P. Jagers and F. C. Klebaner, "What can be observed in real time PCR and when does it show?", J. Math. Biol. 76(3) (2018) 679–695, Proofs, proof of Theorem 2 (i.i.d. uniform variables `U_{n,j}`), https://doi.org/10.1007/s00285-017-1154-1.
