# Halting computation of a deterministic channel machine

Let $D$ be a deterministic channel
machine with initial state $s_0$ and halting state $s_{\mathrm{halt}}$. A halting computation of $D$
is a finite path in its transition graph from $(s_0, \varepsilon)$, the initial state with an empty
channel, to $(s_{\mathrm{halt}}, x)$ for some channel content $x$. It is given by the list of its
configurations and the list of the actions between them.

## Sources

- [T. Brihaye, M. Estiévenart, G. Geeraerts, H.-M. Ho, B. Monmege and N. Sznajder, *Real-Time Synthesis is Hard!* (Section 3, Deterministic channel machines, pp. 8–9, and Appendices C and D, pp. 17 and 19)](<https://arxiv.org/abs/1606.07124v1>)
- [H.-M. Ho, R. Zhou and T. M. Jones, *On Verifying Timed Hyperproperties* (Section 4, p. 20:11)](<https://doi.org/10.4230/LIPIcs.TIME.2019.20>)
