# Coarsening does not decrease the count-log-count sum

Let `f : ι → α` and `g : ι → β` be
families over the same finite index type such that `f i = f j` implies `g i = g j` for all `i`
and `j` (`Setoid.ker f ≤ Setoid.ker g`). Then `countLogCount f ≤ countLogCount g`.

## Sources

- N. W. Hanson, K. M. Konwar, S. J. Hallam, "LCA*: an entropy-based measure for taxonomic assignment within assembled metagenomes", Bioinformatics 32 (2016) 3535–3542, Section 2.1 (the observation that a reduction `A'` of `A` conveys no new information about `A`).
