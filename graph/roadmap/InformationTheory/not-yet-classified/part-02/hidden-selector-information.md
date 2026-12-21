# Hiding one fair channel selector costs at most one bit per block

A fair independent switch chooses one of two finite channels for the entire observation.
For any input law, the mutual information of the mixed channel differs from the average
of the two separate informations by at most $\log 2$ nats, regardless of alphabet size.
Consequently, for a sequence of finite block experiments with common inputs in each pair,
if the per-letter informations converge separately, the mixed per-letter information tends
to their arithmetic mean. Mutual information here is output entropy less mean row entropy;
no positivity of individual cells or independence of the letters is required.

## Sources

- Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition of August 16, 2024, Part IV, Exercise IV.18, (IV.5), p. 465, for the channel with a hidden fair selector; the bound of one bit per block and the limit of the normalized informations are proved here. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>
