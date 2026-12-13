# The GR(1) winning region as a nested fixpoint

For a game structure with finitely many input valuations and finitely many output valuations, and sets of states $p_1, \dots, p_m$ and $q_1, \dots, q_n$ with $m, n \ge 1$, the set of states from which the system has a winning strategy for the GR(1) condition $\bigwedge_{i=1}^{m} \mathbf{GF}\, p_i \to \bigwedge_{j=1}^{n} \mathbf{GF}\, q_j$ equals

$$\nu Z.\, \bigcap_{j=1}^{n} \mu Y.\, \bigcup_{i=1}^{m} \nu X.\, \bigl((q_j \cap \mathrm{Cpre}(Z)) \cup \mathrm{Cpre}(Y) \cup (p_i^{c} \cap \mathrm{Cpre}(X))\bigr),$$

where $\mathrm{Cpre}$ is the controllable predecessor defined below and $p_i^{c}$ is the complement of $p_i$.

Here a game structure has input valuations chosen by the environment and output valuations chosen by the system, its states being the pairs of an input and an output valuation, initial constraints $\theta_e$ (on inputs) and $\theta_s$, and transition constraints $\rho_e$ and $\rho_s$. In each step the environment first chooses an input allowed by $\rho_e$ and the system then chooses an output allowed by $\rho_s$. A strategy of the system may use memory, and it wins from a state $s$ when every play from $s$ that follows it is won by the system: a finite play exactly when the environment has no allowed input at its last state, and an infinite play when every $q_j$ is visited infinitely often whenever every $p_i$ is. A play also ends, and is then lost, when the environment chooses an allowed input to which the strategy gives no output. The initial constraints play no role. $\mathrm{Cpre}(S)$ is the set of states $s$ such that for every input allowed by $\rho_e$ at $s$ there is an output allowed by $\rho_s$ for which the resulting state lies in $S$.

## Sources

- R. Bloem, B. Jobstmann, N. Piterman, A. Pnueli and Y. Sa'ar, "Synthesis of Reactive(1) designs", *Journal of Computer and System Sciences* 78(3):911–938, 2012, Section 2.3 (game structures, plays and winning), Section 3 (the µ-calculus over game structures and its controllable-predecessor operator) and Section 3.2 (Equation (3), Lemma 2, and the Figure 1 implementation, which iterates a single set variable $Z$), <https://www.cse.chalmers.se/~piterman/publications/2012/BJPPS12.pdf> The source states Lemma 2, citing Y. Kesten, N. Piterman and A. Pnueli, *Information and Computation* 200(1) (2005), 35–61, for finite game structures and for the vector form of Equation (3), with variables $Z_1, \dots, Z_n$; the single-variable form above is the translation of its footnote 5. Numbering of the authors' preprint of 25 May 2011.
