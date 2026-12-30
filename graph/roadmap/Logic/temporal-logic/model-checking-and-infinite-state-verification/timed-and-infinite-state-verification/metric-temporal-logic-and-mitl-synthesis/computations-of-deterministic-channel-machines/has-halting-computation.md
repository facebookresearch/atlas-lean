# Halting problem for deterministic channel machines

The halting problem asks, for a
deterministic channel machine $D$ with initial state $s_0$ and halting state $s_{\mathrm{halt}}$,
whether $D$ has a halting computation: a finite path in its transition graph from
$(s_0, \varepsilon)$, the initial state with an empty channel, to $(s_{\mathrm{halt}}, x)$ for some
channel content $x$.

## Sources

- [T. Brihaye, M. Estiévenart, G. Geeraerts, H.-M. Ho, B. Monmege and N. Sznajder, *Real-Time Synthesis is Hard!* (Section 3, Deterministic channel machines, pp. 8–9, and Appendices C and D, pp. 17 and 19)](<https://arxiv.org/abs/1606.07124v1>)
- [H.-M. Ho, R. Zhou and T. M. Jones, *On Verifying Timed Hyperproperties* (Section 4, p. 20:11)](<https://doi.org/10.4230/LIPIcs.TIME.2019.20>)
