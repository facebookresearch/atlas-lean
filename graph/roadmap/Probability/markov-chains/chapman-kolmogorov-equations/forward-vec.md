# Forward vector of a time-inhomogeneous chain

For a finite set of states $S$, initial
weights $\mu$ and step weights $K_t(s, s')$, the forward vector is defined by $\alpha_0 = \mu$ and

$$\alpha_{n+1}(s) = \sum_{s' \in S} \alpha_n(s')\, K_n(s', s).$$

## Sources

- Y. Rosen, J. Eizenga and B. Paten, "Modelling haplotypes with respect to reference cohort variation graphs", Bioinformatics 33 (2017) i118–i123, Section 2.3 (the sum is computed for all prefixes of the haplotype, left to right).
