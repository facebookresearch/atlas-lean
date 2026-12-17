# Selecting a Boolean predictor on a shared validation batch

Fix a finite nonempty list of Boolean hypotheses and a Boolean target on a finite discrete
example space with any probability law. Draw $m>0$ fresh examples independently from that
law, and select a hypothesis of least observed error. For any $t>0$, except on an event of
probability at most $2N\exp(-2mt^2)$, its true error is at most $2t$ above the best true
error in the list, where $N$ is the number of hypotheses. All hypotheses use the same
validation examples; ties in empirical error may be resolved by any fixed minimizer.

## Sources

- R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1), May 2021 edition, Exercise 3.40(a–b), pp. 89–90, asks about checking a hypothesis and improving confidence in the learning setting of §3.4. The explicit shared-validation estimate for a supplied list and arbitrary finite example law is proved here.
