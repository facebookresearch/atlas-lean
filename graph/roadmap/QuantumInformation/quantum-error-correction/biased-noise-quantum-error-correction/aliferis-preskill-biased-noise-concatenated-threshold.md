# Aliferis–Preskill asymmetric concatenated threshold under biased noise

Aliferis and Preskill construct fault-tolerant gadgets for a concatenated code $C_1 \triangleright C_2$ ($C_1$ an odd-length dual-basis repetition code, $C_2$ a concatenated CSS code) using biased-noise CPHASE gates, $|+\rangle$ preparations, and $\sigma_x$ measurements, proving a higher threshold lower bound than for unbiased noise.

**Noise model (local stochastic biased noise).** For any $r$ specified locations of which $s$ are non-dephasing faults at CPHASE gates, the sum of the probabilities of all fault paths faulty at those locations is at most $\varepsilon^{r-s}(\varepsilon')^{s}$, where $\varepsilon$ bounds faults in preparations and measurements and dephasing faults in CPHASE gates, and $\varepsilon' \ll \varepsilon$ bounds all other faults in CPHASE gates; dephasing faults have Kraus operators diagonal in the computational basis. The bias is $\varepsilon / \varepsilon'$. The inner code $C_1$ protects against dephasing, mapping highly biased noise to a more balanced effective noise model with reduced noise strength.

**Result (Aliferis–Preskill 2008).** For bias $10^4$, $2.50 \times 10^{-3}$ is a lower bound on the accuracy threshold for universal quantum computation under this noise model (attained at $n = r = 11$); for bias $10^3$ the bound is $1.54 \times 10^{-3}$ (at $n = r = 7$). Decoding $C_2$ with the information about which $C_1$-protected measurements had close votes improves the bounds to $2.09 \times 10^{-3}$ (bias $10^3$) and $3.51 \times 10^{-3}$ (bias $10^4$), compared with the lower bound $0.67 \times 10^{-3}$ for local stochastic noise without bias.

## Depends on

- [Logical error rate and bit-flip floor of the repetition-cat code](logical-error-rate-and-bit-flip-floor-of-repetition-cat-code.md)
- [Concatenated quantum code](../fault-tolerance-and-threshold/concatenated-quantum-code.md)
- [Error recursion for concatenated fault-tolerant codes](../error-recursion-for-concatenated-fault-tolerant-codes.md)
- [Threshold theorem](../fault-tolerance-and-threshold/threshold-theorem.md)

## Proof depends on

- [Logical error rate and bit-flip floor of the repetition-cat code](logical-error-rate-and-bit-flip-floor-of-repetition-cat-code.md)
- [Error recursion for concatenated fault-tolerant codes](../error-recursion-for-concatenated-fault-tolerant-codes.md)
- [Threshold theorem](../fault-tolerance-and-threshold/threshold-theorem.md)

## Sources

- P. Aliferis and J. Preskill, *Fault-tolerant quantum computation against biased noise*, Phys. Rev. A 78 (2008), 052331 (`arXiv:0710.1301v3`), main text and Appendices A–D. [https://doi.org/10.1103/PhysRevA.78.052331](https://doi.org/10.1103/PhysRevA.78.052331)
