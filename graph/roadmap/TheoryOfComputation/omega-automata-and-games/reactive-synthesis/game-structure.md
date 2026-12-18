# Game structure

A game structure has input valuations $X$, chosen by the environment, and
output valuations $Y$, chosen by the system; its states are the pairs $(x, y) \in X \times Y$. It
consists of an initial constraint $\theta_e \subseteq X$ on inputs, an initial constraint
$\theta_s \subseteq X \times Y$ on states, a transition constraint $\rho_e$ of the environment,
where $\rho_e(s, x)$ says that the input $x$ is allowed at the state $s$, and a transition
constraint $\rho_s$ of the system, where $\rho_s(s, x, y)$ says that the output $y$ is allowed at
the state $s$ after the input $x$. In each step from a state $s$, the environment chooses an
allowed input $x$, the system then chooses an allowed output $y$, and the next state is $(x, y)$.

The source takes $X$ and $Y$ to be the sets of valuations of finitely many input variables and of
finitely many output variables over finite domains, and includes the winning condition in the
game structure; here $X$ and $Y$ are any sets, and the winning condition is given separately.

## Sources

- R. Bloem, B. Jobstmann, N. Piterman, A. Pnueli and Y. Sa'ar, "Synthesis of Reactive(1) designs", *Journal of Computer and System Sciences* 78(3):911–938, 2012, numbering of the authors' preprint of 25 May 2011 (the version read): Section 2.3.
