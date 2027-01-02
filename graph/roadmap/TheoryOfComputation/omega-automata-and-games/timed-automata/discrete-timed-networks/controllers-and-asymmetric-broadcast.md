# Rendezvous–broadcast systems with a controller process, and asymmetric-broadcast systems

**A controller.** Given two [RB-templates](rb-systems.md) $P_C$ and $P$ with the same atomic propositions $AP$, the same number $k$ and the same rendezvous actions with their numbers of participants, the *RBC-system* $P_C \cup P^n$, for $n \ge 1$, is defined like the [RB-system](rb-systems.md) $P^{n+1}$, except that process $1$, the *controller*, follows the template $P_C$ while processes $2, \ldots, n+1$ follow $P$; $P_C \cup P^\infty$ is the union of these systems over all $n \ge 1$. Its executions are split by role: $\mathrm{exec}(P_C \cup P^\infty)$ consists of the executions of process $2$, a non-controller process, along its runs, and $\mathrm{exec}(P_C \cup P^\infty)_C$ of those of the controller. Every other non-controller process gives the same set as process $2$.

**Asymmetric broadcast.** An *RBA-template* comes, besides its number $k$ and its rendezvous actions with their numbers of participants, with its own finite set $\Sigma_{\mathrm{bcts}}$ of broadcast actions, disjoint from the rendezvous actions, which the problems about it also take as input. It is a process template whose edge labels are the rendezvous letters together with a send label $b_{\mathrm{snd}}$ and a receive label $b_{\mathrm{rcv}}$ for each $b \in \Sigma_{\mathrm{bcts}}$, such that every state has an outgoing $b_{\mathrm{rcv}}$-edge for every $b \in \Sigma_{\mathrm{bcts}}$. Its *RBA-system* $P^n$ has the configurations, initial configurations and rendezvous transitions of an RB-system; in place of symmetric broadcasts it has *asymmetric broadcasts*: for some $b \in \Sigma_{\mathrm{bcts}}$ and some process $i$, process $i$ moves along a $b_{\mathrm{snd}}$-edge while every other process moves along a $b_{\mathrm{rcv}}$-edge. The system $P^\infty$ and its executions are defined as for RB-systems.

## Depends on

- [Rendezvous–broadcast systems](rb-systems.md)

## Proof depends on

None.

## Sources

- B. Aminof, S. Rubin, F. Spegni and F. Zuleger, *Parameterized model-checking of discrete-timed networks and symmetric-broadcast systems*, Logical Methods in Computer Science 21(2), 2025, article 27, doi:10.46298/lmcs-21(2:27)2025, read as arXiv:2310.02466v4, <https://arxiv.org/abs/2310.02466v4>, which carries the journal's page numbers: §3.5, pp. 27:13–27:14 (RBC-systems and their two sets of executions, RBA-templates and RBA-systems). The source builds RBC-systems exactly as in its Definition 3.2, which takes RB-templates (p. 27:13), and its construction for Theorem 3.10 needs a broadcast edge at every state (p. 27:14); the page defines RBC-systems for RB-templates.
