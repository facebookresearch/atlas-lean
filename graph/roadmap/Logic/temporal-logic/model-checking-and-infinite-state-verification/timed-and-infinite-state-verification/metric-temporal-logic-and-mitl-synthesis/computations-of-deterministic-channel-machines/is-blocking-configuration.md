# Blocking configuration of a deterministic channel machine

Let $D$ be a deterministic
channel machine with initial state $s_0$, halting state $s_{\mathrm{halt}}$ and transition relation
$\Delta$. A blocking configuration of $D$ is a pair $(s, x)$ of a control state $s$ and a channel
content $x$ such that

- $(s, x)$ is reachable in the transition graph of $D$ from $(s_0, \varepsilon)$, the initial state
  with an empty channel;
- $s \neq s_{\mathrm{halt}}$, and every transition from $s$ in $\Delta$, if there is any, is a read;
- $x$ is empty, or $\Delta$ has no transition from $s$ that reads the first letter of $x$.

## Sources

- [T. Brihaye, M. Estiévenart, G. Geeraerts, H.-M. Ho, B. Monmege and N. Sznajder, *Real-Time Synthesis is Hard!* (Section 3, Deterministic channel machines, pp. 8–9, and Appendices C and D, pp. 17 and 19)](<https://arxiv.org/abs/1606.07124v1>).
