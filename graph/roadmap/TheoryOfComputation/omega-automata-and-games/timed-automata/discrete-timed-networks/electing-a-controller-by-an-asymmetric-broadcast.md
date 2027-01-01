# Electing a controller by an asymmetric broadcast

Let $P_C=\langle AP,\Sigma_{\mathrm{rdz}}\cup\{b\},S_C,I_C,R_C,\lambda_C\rangle$ and $P=\langle AP,\Sigma_{\mathrm{rdz}}\cup\{b\},S,I,R,\lambda\rangle$ be [RB-templates](rb-systems.md) with the same number $k$ and the same rendezvous actions, each with the same number of participants in both, as the controller system requires. Let $c$ and $p$ be two distinct atomic propositions not in $AP$, and $e$ a broadcast action distinct from $b$ and from the rendezvous actions. Let $P'$ be the [RBA-template](controllers-and-asymmetric-broadcast.md) with the same $k$ and rendezvous actions, with the same numbers of participants, the two broadcast actions $e$ and $b$, the atomic propositions $AP\cup\{c,p\}$, and:

- states: a new state $\iota$, a copy $(s,\mathsf C)$ of each $s\in S_C$ and a copy $(s,\mathsf N)$ of each $s\in S$, with $\iota$ the only initial state;
- labels: $\lambda'(\iota)=\varnothing$, $\lambda'(s,\mathsf C)=\lambda_C(s)\cup\{c\}$ and $\lambda'(s,\mathsf N)=\lambda(s)\cup\{p\}$;
- edges from $\iota$: if $I\ne\varnothing$, an $e_{\mathrm{snd}}$-edge to $(s,\mathsf C)$ for each $s\in I_C$ and an $e_{\mathrm{rcv}}$-edge to $(s,\mathsf N)$ for each $s\in I$; if $I=\varnothing$, an $e_{\mathrm{rcv}}$-loop; and in both cases a $b_{\mathrm{rcv}}$-loop;
- edges of the copy of $P_C$: an edge $(s,\mathsf C)\xrightarrow{x}(s',\mathsf C)$ for each rendezvous edge $s\xrightarrow{x}s'$ of $P_C$, a $b_{\mathrm{snd}}$-edge $(s,\mathsf C)\to(s',\mathsf C)$ for each broadcast edge $s\to s'$ of $P_C$, and a $b_{\mathrm{rcv}}$-loop and an $e_{\mathrm{rcv}}$-loop at each $(s,\mathsf C)$;
- edges of the copy of $P$: an edge $(s,\mathsf N)\xrightarrow{x}(s',\mathsf N)$ for each rendezvous edge $s\xrightarrow{x}s'$ of $P$, a $b_{\mathrm{rcv}}$-edge $(s,\mathsf N)\to(s',\mathsf N)$ for each broadcast edge $s\to s'$ of $P$, and an $e_{\mathrm{rcv}}$-loop at each $(s,\mathsf N)$.

For a word $\xi$ over $2^{AP\cup\{c,p\}}$ and $a\in\{c,p\}$, let $(\xi)_a$ be the subsequence of the letters of $\xi$ that contain $a$, and let $\xi|_{AP}$ be the word obtained from $\xi$ by intersecting every letter with $AP$; let $\varepsilon$ be the empty word. Then

$$
\mathrm{exec}(P_C\cup P^\infty)_C=\{(\xi)_c|_{AP}:\xi\in\mathrm{exec}(P'^\infty)\}\setminus\{\varepsilon\},\qquad
\mathrm{exec}(P_C\cup P^\infty)=\{(\xi)_p|_{AP}:\xi\in\mathrm{exec}(P'^\infty)\}\setminus\{\varepsilon\}.
$$

$P'$ is computed from $P_C$ and $P$ in linear time. The first broadcast $e$ elects the controller; afterwards every broadcast is a $b$ sent by the controller.

## Depends on

- [Rendezvous–broadcast systems](rb-systems.md)
- [Rendezvous–broadcast systems with a controller process, and asymmetric-broadcast systems](controllers-and-asymmetric-broadcast.md)

## Proof depends on

None.

## Expansion

- Source check: compare the construction with the first part of the proof of Theorem 3.10 of the source below.

## Sources

- B. Aminof, S. Rubin, F. Spegni and F. Zuleger, *Parameterized model-checking of discrete-timed networks and symmetric-broadcast systems*, Logical Methods in Computer Science 21(2), 2025, article 27, doi:10.46298/lmcs-21(2:27)2025, §3.5, Theorem 3.10, for the statement, as background. The construction in this form and its proof are derived here.
