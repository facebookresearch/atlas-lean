# The Erlang C formula for real server counts

For offered load $a>0$ and real staffing $s>a$, put
$C(s,a)=(\int_0^\infty at(1+t)^{s-1}e^{-at}\,dt)^{-1}$. At an integer $n>a$ it is the Erlang C
value $u/(\sum_{j=0}^{n-1}a^j/j!+u)$, where $u=a^n/(n!(1-a/n))$. For fixed $a$ it decreases
strictly as $s$ increases. For each $\beta>0$, $C(a+\beta\sqrt a,a)$ converges as $a\to\infty$
to $(1+\beta\Phi(\beta)/\varphi(\beta))^{-1}$, using the standard normal CDF and density. The
staffing level $a+\beta\sqrt a$ in this limit is a real number, so no rounding is needed.

## Remarks

The source's claims beyond the statement above. Monotonicity in the offered load $a$ at fixed $\beta$ is a different question.
Janssen, van Leeuwaarden and Zwart pose it as Conjecture 2 in their *Queueing Systems* note.
D’Auria’s preprint (Theorem 1) states that, for each fixed $\beta>0$, $C(a+\beta\sqrt a,a)$
decreases strictly in $a$, so that $C(a+\beta\sqrt a,a)>(1+\beta\Phi(\beta)/\varphi(\beta))^{-1}$
for every $a>0$. D’Auria compares the tails of $(1+X_a)^{\sqrt a}$, where $X_a$ has density
$at(1+t)^{a-1}e^{-at}$ for $t>0$. The source is a preprint; no published version is listed.

## Sources

- A. J. E. M. Janssen, J. S. H. van Leeuwaarden and B. Zwart, *Refining Square Root Staffing by Expanding Erlang C*, [§2, (2.1), (2.5), and Theorem 3](https://nuhagphp.univie.ac.at/janssen/data/p166.pdf#page=3), for the continuation to real staffing and the square-root staffing limit.
- I. Adan and J. Resing, *Queueing Systems* (2015), [§5.1, (5.1), p. 44](https://www.win.tue.nl/~iadan/queueing.pdf#page=44), for the integer-server delay probability.
- A. J. E. M. Janssen, J. S. H. van Leeuwaarden and B. Zwart, *A lower bound for the Erlang C formula in the Halfin–Whitt regime*, Queueing Systems 68 (2011), 361–363, [p. 363](https://doi.org/10.1007/s11134-011-9244-z), for Conjecture 2 and its distinction from monotonicity in $s$.
- B. D’Auria, *A short note on the monotonicity of the Erlang C formula in the Halfin–Whitt regime*, [arXiv:1112.3689v1](https://arxiv.org/abs/1112.3689v1) (2011), equations (3)–(4) and Theorem 1 with its proof, equations (5)–(7).
- Strict decrease in $s$ at fixed $a$ is derived here: the integrand increases strictly in $s$ for $t>0$.
