# Trace of the normalized perfect-matching covariance

For any probability law on the
labelled perfect matchings of a finite loopless multigraph on $2m$ vertices, let $x_e$ be the
probability of selecting label $e$. On the $s$ labels with $x_e>0$, the random vector with
coordinates $(\mathbf{1}_{e\in M}-x_e)/\sqrt{x_e}$ has positive semidefinite covariance and
trace $s-m$.

## Sources

- OpenAI, *Entropy and Face Dimension of the Perfect-Matching Polytope*, [Appendix B.3, Eq. (77), p. 41](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Entropy-and-Face-Dimension-of-the-Perfect-Matching-Polytope-September-23-2026/main.pdf#page=41) (not read; unverified), computes the trace for an entropy-maximizing law. The statement for an arbitrary law is proved here. Looplessness is retained to match the paper's graph convention; counting both endpoint incidences already excludes loops from a perfect matching.
