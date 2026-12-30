# Blocking deterministic channel machine

A deterministic channel machine is blocking if one
of its computations reaches a blocking configuration: a pair $(s, x)$ of a control state $s$ other
than the halting state and a channel content $x$ such that every transition from $s$, if there is
any, is a read, and either $x$ is empty or no transition from $s$ reads the first letter of $x$.

## Sources

- [T. Brihaye, M. Estiévenart, G. Geeraerts, H.-M. Ho, B. Monmege and N. Sznajder, *Real-Time Synthesis is Hard!* (Section 3, Deterministic channel machines, pp. 8–9, and Appendices C and D, pp. 17 and 19)](<https://arxiv.org/abs/1606.07124v1>).
