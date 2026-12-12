# Strategy of the system

A strategy of the system with memory domain $M$ consists of an
initial memory value $m_0 \in M$ and a partial function $f$ that, given a memory value $m$, a
state $s$ and an input $x$, may give a new memory value $m'$ and an output $y$, written
$f(m, s, x) = (m', y)$; whenever $x$ is allowed at $s$ and $f(m, s, x) = (m', y)$, the output $y$
is allowed at $s$ after $x$.

The source defines strategies for finite game structures, with any memory domain; here the game
structure may be any.

## Sources

- R. Bloem, B. Jobstmann, N. Piterman, A. Pnueli and Y. Sa'ar, "Synthesis of Reactive(1) designs", *Journal of Computer and System Sciences* 78(3):911–938, 2012, numbering of the authors' preprint of 25 May 2011 (the version read): Section 2.3.
