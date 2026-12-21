# Universal propriety criterion for singleton and unordered-pair log scores

For true label $i$, a positive rate $s_i$ reports the singleton and rate $a_{ij}$
reports the unordered pair $\{i,j\}$, with each row normalized (ordinarily $a_{ii}=0$).
Score a report by the log of its predicted total mass. The true law is the unique
maximizer for every positive categorical law exactly when $a_{ij}=a_{ji}$ on every
pair. Rates may vanish. Equivalently, unnormalized positive predictions may be used,
subtracting the log of their sum; uniqueness then means proportionality.

## Sources

- R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1), May 2021 arXiv edition, Definition 8.1, p. 207, fixes a positive finite reference law. The universal propriety criterion for logarithmic training on singleton and unordered-pair reports is proved here.
