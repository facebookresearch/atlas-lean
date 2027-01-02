# Transition graph of a deterministic channel machine

Let $D$ be a deterministic channel
machine with finite sets $S$ of control states and $M$ of messages and with transition relation
$\Delta$. The vertices of its transition graph are the configurations $(s, x)$, pairs of a control
state $s \in S$ and a finite word $x$ over $M$, the content of the channel from head to tail. Its
labelled edges are

- $(s, x) \xrightarrow{m!} (s', xm)$ for each $(s, m!, s') \in \Delta$ and each word $x$, which
  writes $m$ at the tail of the channel;
- $(s, mx) \xrightarrow{m?} (s', x)$ for each $(s, m?, s') \in \Delta$ and each word $x$, which
  reads $m$ from the head of the channel.

## Sources

- [T. Brihaye, M. Estiévenart, G. Geeraerts, H.-M. Ho, B. Monmege and N. Sznajder, *Real-Time Synthesis is Hard!* (Section 3, Deterministic channel machines, pp. 8–9, and Appendices C and D, pp. 17 and 19)](<https://arxiv.org/abs/1606.07124v1>)
- [H.-M. Ho, R. Zhou and T. M. Jones, *On Verifying Timed Hyperproperties* (Section 4, p. 20:11)](<https://doi.org/10.4230/LIPIcs.TIME.2019.20>)
