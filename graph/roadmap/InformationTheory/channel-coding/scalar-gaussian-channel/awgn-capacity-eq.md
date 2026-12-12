# Scalar AWGN variational capacity

**Scalar AWGN variational capacity** (headline). For `P ≥ 0` and `N > 0`, given the all-law
converse (every admissible input law gives at most `log (1 + P / N) / (2 log 2)` bits) and, when
`P > 0`, Gaussian attainment (the centered Gaussian input of variance `P` gives exactly that
value), the supremum of the mutual information over all admissible input laws is
`ofReal (log (1 + P / N) / (2 log 2))`. At `P = 0` neither hypothesis is used. The noise premise
`N > 0` is part of the statement but unused by the assembly, since it enters only through the
converse (which fails for the noiseless channel, see `awgnCapacity_noiseless`). For the attainment
discharged, see `awgnCapacity_eq_of_converse`; for both, `awgnCapacity_eq_ofReal_log`.
